import FormalDP.Papers.PreciseEfficiency.LowerBounds.Information.Average
import FormalDP.Papers.PreciseEfficiency.Setup.Priors
import FormalDP.Statistics.DQM.Markov
import FormalDP.Statistics.DQM.ReferenceMeasure
import FormalDP.PrivateStatistics.Risk.Comparison
import FormalDP.PrivateStatistics.Risk.Minimax
import FormalDP.Analysis.Asymptotics
import FormalDP.PrivateStatistics.Risk.AffineTarget
import FormalDP.PrivateStatistics.Risk.TargetPerturbation

/-!
# Papers / PreciseEfficiency / LowerBounds / Sampling

Local Bayes bounds yield sampling lower bounds on fixed and expanding parameter windows.
-/

section

/-! Classical finite-sample Bayes bounds for actual randomized iid estimators.
This is the van Trees step for the sampling branch of `thm:local-minimax`.
The information bound concerns the original sampling model and is independent
of the estimator. No privacy hypothesis or finite-risk hypothesis is imposed. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology Matrix.Norms.Elementwise NNReal ENNReal RealInnerProductSpace
namespace FormalDP
variable {p : ℕ}
local instance samplingBayesContinuousENorm : ContinuousENorm (Matrix (Fin p) (Fin p) ℝ) :=
  SeminormedAddGroup.toESeminormedAddMonoid.toContinuousENorm

/-- A measurable PSD field below a fixed matrix is integrable, and the same
matrix bounds its probability average. -/
theorem average_information_le_const {Ω : Type*} [MeasurableSpace Ω]
    (π : Measure Ω) [IsProbabilityMeasure π]
    (I : Ω → Matrix (Fin p) (Fin p) ℝ) (hI : AEStronglyMeasurable I π)
    (L : Matrix (Fin p) (Fin p) ℝ)
    (hp : ∀ᵐ θ ∂π, (I θ).PosSemidef)
    (hb : ∀ᵐ θ ∂π, (L - I θ).PosSemidef) :
    Integrable I π ∧ (L - ∫ θ, I θ ∂π).PosSemidef := by
  have hi : Integrable I π := Integrable.of_bound hI ‖L‖ (by
    filter_upwards [hp, hb] with θ hθ hbound
    exact posSemidef_norm_le_of_difference hθ hbound)
  have hc : Convex ℝ {A : Matrix (Fin p) (Fin p) ℝ | A.PosSemidef} := by
    intro A hA B hB a b ha hb hab
    exact (hA.smul ha).add (hB.smul hb)
  have havg := hc.integral_mem matrix_posSemidef_isClosed hb ((integrable_const L).sub hi)
  rw [integral_sub (integrable_const L) hi, integral_const] at havg
  exact ⟨hi, by simpa using havg⟩

namespace SmoothPrior

/-- Actual affine priors on fixed root-n balls, with exact normalized Fisher.
The base prior is supported in the unit ball; there is no dimension restriction.
Only n=0 uses an arbitrary legal scale, outside the stated normalization. -/
theorem exists_rootN_priors (π : SmoothPrior p)
    (hs : ∀ θ ∈ tsupport (fun θ => (π.density θ : ℝ)), ‖θ‖ ≤ 1)
    {U : Set (E p)} (hU : IsOpen U) (θ₀ : U) (R : ℝ≥0) (hR : R ≠ 0) :
    ∃ πn : ℕ → SmoothPrior p,
      (∀ n : ℕ, 0 < n → (n : ℝ)⁻¹ • operatorMatrix p (fisherInformation (πn n).score) =
        ((R : ℝ)⁻¹ ^ 2) • operatorMatrix p (fisherInformation π.score)) ∧
      ∀ᶠ n : ℕ in atTop,
        tsupport (fun θ => ((πn n).density θ : ℝ)) ⊆ U ∧
        ∀ θ ∈ tsupport (fun θ => ((πn n).density θ : ℝ)),
          ‖θ - θ₀.val‖ ≤ (R : ℝ) / Real.sqrt (n : ℝ) := by
  let c : ℕ → ℝ≥0 := fun n => if n = 0 then 1 else R / NNReal.sqrt (n : ℝ≥0)
  have hc : ∀ n, c n ≠ 0 := by
    intro n
    dsimp [c]
    split_ifs with hn
    · exact one_ne_zero
    · exact div_ne_zero hR (by simpa using hn)
  let πn := fun n => π.affine θ₀.val (c n) (hc n)
  have hw : ∀ n : ℕ, 0 < n → ∀ θ ∈ tsupport (fun θ => ((πn n).density θ : ℝ)),
      ‖θ - θ₀.val‖ ≤ (R : ℝ) / Real.sqrt (n : ℝ) := by
    intro n hn θ hθ
    have hh := affinePriorDensity_support_radius π.density 1 hs θ₀.val (c n) (hc n) θ hθ
    simpa only [c, ite_eq_right hn.ne', NNReal.coe_div, Real.coe_sqrt, NNReal.coe_natCast, mul_one] using hh
  refine ⟨πn, ?_, ?_⟩
  · intro n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hR0 : (R : ℝ) ≠ 0 := by exact_mod_cast hR
    dsimp only [πn]
    rw [π.affine_fisher, smul_smul]
    congr 1
    simp only [c, ite_eq_right hn.ne', NNReal.coe_div, Real.coe_sqrt, NNReal.coe_natCast,
      inv_div, div_pow, Real.sq_sqrt (Nat.cast_nonneg n), inv_pow]
    field_simp
  · obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds θ₀.property)
    have hr : Tendsto (fun n : ℕ => (R : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    filter_upwards [hr.eventually (gt_mem_nhds hδ), eventually_gt_atTop (0 : ℕ)] with n hn hnpos
    refine ⟨?_, hw n hnpos⟩
    intro θ hθ
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    exact (hw n hnpos θ hθ).trans_lt hn

end SmoothPrior

namespace DQMDensityModel
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace.CountablyGenerated Y] {μ : Measure X}
  {U : Set (E p)}

/-- The original Fisher bound on a smooth prior's support yields a normalized
Bayes lower bound for every randomized iid mechanism and measurable estimator.
Prior information is retained exactly, rather than assumed negligible. -/
private theorem sampling_bayesRisk_lower_sigmaFinite [SigmaFinite μ] (M : DQMDensityModel μ U) (θ₀ : U)
    {n : ℕ} (hn : 0 < n) (K : Mechanism X Y n) (π : SmoothPrior p)
    (hsupport : tsupport (fun θ => (π.density θ : ℝ)) ⊆ U)
    (L : Matrix (Fin p) (Fin p) ℝ)
    (hL : ∀ θ : U, θ.val ∈ tsupport (fun θ => (π.density θ : ℝ)) →
      (L - operatorMatrix p (fisherInformation (M.score θ))).PosSemidef)
    (T : Y → E p) (hT : Measurable T) (W : E p →L[ℝ] E p)
    (hW : PositiveSemidefinite W) :
    (L + (n : ℝ)⁻¹ • operatorMatrix p (fisherInformation π.score)).PosDef ∧
    ENNReal.ofReal (finiteInverseLoss (operatorMatrix p W)
      (L + (n : ℝ)⁻¹ • operatorMatrix p (fisherInformation π.score))) ≤
      ENNReal.ofReal (n : ℝ) * ∫⁻ θ, ∫⁻ y, quadraticLoss W θ (T y)
        ∂(K.kernel ∘ₘ iidLaw (μ.withDensity fun x => M.density θ x) n) ∂π.law := by
  obtain ⟨A, hl, hf⟩ := M.exists_iidKernelOutput_fisher K.kernel θ₀
  obtain ⟨N, hd, hm, hF⟩ := A.exists_jointScore_model
  have hlaw : ∀ θ : U, (((iidLaw μ n).toFinite ⊗ₘ K.kernel).map Prod.snd).withDensity
      (fun y => N.density θ.val y) = K.kernel ∘ₘ iidLaw (μ.withDensity fun x => M.density θ.val x) n := by
    intro θ
    rw [hd]
    exact hl θ
  have hinfo : ∀ θ : U, LoewnerLE (fisherInformation (N.score θ))
      ((n : ℝ) • fisherInformation (M.score θ)) := by
    intro θ
    rw [hF θ, hf θ, ← iidScore_fisher (M.score θ) n]
    exact kernelScore_fisher_le (iidScore (M.score θ) n) K.kernel
  have hmem : ∀ᵐ θ ∂π.law, θ ∈ tsupport (fun θ => (π.density θ : ℝ)) := by
    exact prior_ae_mem_of_tsupport_subset π.density π.measurable (Set.Subset.refl _)
  let I := fun θ => operatorMatrix p (fisherInformation (N.extendedScore θ₀ θ))
  have hbound : ∀ᵐ θ ∂π.law, ((n : ℝ) • L - I θ).PosSemidef := by
    filter_upwards [hmem] with θ hθ
    have ht : θ ∈ U := hsupport hθ
    have hi := (operatorMatrix_posSemidef_iff _).mpr (hinfo ⟨θ, ht⟩)
    have hb := (hL ⟨θ, ht⟩ hθ).smul (show 0 ≤ (n : ℝ) from Nat.cast_nonneg n)
    have he : domainRetraction U θ₀ θ = ⟨θ, ht⟩ := domainRetraction_coe θ₀ ⟨θ, ht⟩
    change ((n : ℝ) • L - operatorMatrix p (fisherInformation
      (N.score (domainRetraction U θ₀ θ)))).PosSemidef
    rw [he]
    simp only [map_sub, map_smul] at hi
    convert hb.add hi using 1
    rw [smul_sub]
    abel
  have hav := average_information_le_const π.law I
    ((operatorMatrix p).continuous.comp_stronglyMeasurable
      (N.extendedScore_fisher_stronglyMeasurable θ₀)).aestronglyMeasurable
    ((n : ℝ) • L) (Eventually.of_forall fun θ =>
      (operatorMatrix_posSemidef_iff _).mpr (fisherInformation_positiveSemidefinite _)) hbound
  have hJ : Integrable (fun θ => fisherInformation (N.extendedScore θ₀ θ)) π.law := by
    exact ((operatorMatrix p).symm.toContinuousLinearMap.integrable_comp hav.1).congr
      (Eventually.of_forall fun θ => (operatorMatrix p).symm_apply_apply _)
  have ha := averageFisherMatrix_of_ae_scaled (N.extendedKernel θ₀)
    (N.extendedScore θ₀) hJ 1 (Eventually.of_forall fun _ => (one_smul ℝ _).symm)
  have havg : averageFisherMatrix (N.extendedKernel θ₀) π.law (N.extendedScore θ₀) =
      ∫ θ, I θ ∂π.law := by
    rw [ha.2, one_smul]
    exact ((operatorMatrix p).toContinuousLinearMap.integral_comp_comm hJ).symm
  have hjoint := (N.extendedScore_measurable θ₀ hm).aestronglyMeasurable
    (μ := π.law ⊗ₘ N.extendedKernel θ₀)
  have hD : ∀ θ ∈ tsupport (fun θ => (π.density θ : ℝ)),
      Nonempty (KernelDQMAt _ (N.extendedKernel θ₀) (N.extendedScore θ₀ θ).toFun θ) :=
    fun θ hθ => N.extendedKernel_dqmAt_exists θ₀ ⟨θ, hsupport hθ⟩
  have hVT := π.vanTrees_weighted (N.extendedKernel θ₀) (N.extendedScore θ₀)
    hjoint ha.1 hD T hT W hW
  have hc : 0 < (n : ℝ) := by exact_mod_cast hn
  have hb : (L - (n : ℝ)⁻¹ • averageFisherMatrix (N.extendedKernel θ₀)
      π.law (N.extendedScore θ₀)).PosSemidef := by
    rw [havg]
    have hh := hav.2.smul (inv_nonneg.mpr hc.le)
    simpa only [smul_sub, smul_smul, inv_mul_cancel₀ hc.ne', one_smul] using hh
  have hnorm := normalized_inverseRisk_of_domination (operatorMatrix p W)
    (operatorMatrix p (fisherInformation π.score)) _ L
    ((operatorMatrix_posSemidef_iff W).mpr hW)
    (π.totalInformation_posDef _ _ hjoint ha.1) hc hb _ hVT
  refine ⟨hnorm.1, hnorm.2.trans_eq ?_⟩
  congr 1
  apply lintegral_congr_ae
  filter_upwards [hmem] with θ hθ
  rw [N.extendedKernel_law θ₀ ⟨θ, hsupport hθ⟩, hlaw ⟨θ, hsupport hθ⟩]

/-- The actual Bayes lower bound under an arbitrary common dominating measure.
An internal sigma-finite restriction preserves the entire open-domain model;
the original sampling laws, Fisher bound and prior remain in the conclusion. -/
theorem sampling_bayesRisk_lower (M : DQMDensityModel μ U) (θ₀ : U)
    {n : ℕ} (hn : 0 < n) (K : Mechanism X Y n) (π : SmoothPrior p)
    (hsupport : tsupport (fun θ => (π.density θ : ℝ)) ⊆ U)
    (L : Matrix (Fin p) (Fin p) ℝ)
    (hL : ∀ θ : U, θ.val ∈ tsupport (fun θ => (π.density θ : ℝ)) →
      (L - operatorMatrix p (fisherInformation (M.score θ))).PosSemidef)
    (T : Y → E p) (hT : Measurable T) (W : E p →L[ℝ] E p)
    (hW : PositiveSemidefinite W) :
    (L + (n : ℝ)⁻¹ • operatorMatrix p (fisherInformation π.score)).PosDef ∧
    ENNReal.ofReal (finiteInverseLoss (operatorMatrix p W)
      (L + (n : ℝ)⁻¹ • operatorMatrix p (fisherInformation π.score))) ≤
      ENNReal.ofReal (n : ℝ) * ∫⁻ θ, ∫⁻ y, quadraticLoss W θ (T y)
        ∂(K.kernel ∘ₘ iidLaw (μ.withDensity fun x => M.density θ x) n) ∂π.law := by
  obtain ⟨s, _, hσ, hlaw⟩ := M.exists_sigmaFinite_restriction θ₀
  letI : SigmaFinite (μ.restrict s) := hσ
  let N := M.restrictReference s hlaw
  have hNL : ∀ θ : U, θ.val ∈ tsupport (fun θ => (π.density θ : ℝ)) →
      (L - operatorMatrix p (fisherInformation (N.score θ))).PosSemidef := by
    intro θ hθ
    simpa only [N, M.restrictReference_fisher] using hL θ hθ
  obtain ⟨hpos, hbound⟩ := N.sampling_bayesRisk_lower_sigmaFinite
    θ₀ hn K π hsupport L hNL T hT W hW
  refine ⟨hpos, hbound.trans_eq ?_⟩
  apply congrArg (ENNReal.ofReal (n : ℝ) * ·)
  apply lintegral_congr_ae
  filter_upwards [prior_ae_mem_of_tsupport_subset π.density π.measurable
    (Set.Subset.refl _)] with θ hθ
  have ht : θ ∈ U := hsupport hθ
  change (∫⁻ y, quadraticLoss W θ (T y)
    ∂(K.kernel ∘ₘ iidLaw ((μ.restrict s).withDensity fun x => M.density θ x) n)) = _
  rw [hlaw ⟨θ, ht⟩]

/-- On a shrinking neighborhood, continuous original Fisher information gives
a uniform classical Bayes bound. The start index is independent of the prior,
mechanism, estimator and PSD loss. This continuity is supplied by the constructed
smooth comparison model when proving the pointwise-DQM sampling endpoint. -/
theorem sampling_bayesRisk_eventually_lower (M : DQMDensityModel μ U) (θ₀ : U)
    (hI : ContinuousAt (fun θ : U => fisherInformation (M.score θ)) θ₀)
    (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0)) {e : ℝ} (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, ∀ (K : Mechanism X Y n) (π : SmoothPrior p),
      tsupport (fun θ => (π.density θ : ℝ)) ⊆ U →
      (∀ θ ∈ tsupport (fun θ => (π.density θ : ℝ)), ‖θ - θ₀.val‖ ≤ r n) →
      ∀ (T : Y → E p), Measurable T → ∀ (W : E p →L[ℝ] E p), PositiveSemidefinite W →
      ENNReal.ofReal (finiteInverseLoss (operatorMatrix p W)
        (operatorMatrix p (fisherInformation (M.score θ₀)) + e • 1 +
          (n : ℝ)⁻¹ • operatorMatrix p (fisherInformation π.score))) ≤
      ENNReal.ofReal (n : ℝ) * ∫⁻ θ, ∫⁻ y, quadraticLoss W θ (T y)
        ∂(K.kernel ∘ₘ iidLaw (μ.withDensity fun x => M.density θ x) n) ∂π.law := by
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.mp hI e he
  filter_upwards [hr.eventually (gt_mem_nhds hδ), eventually_gt_atTop (0 : ℕ)] with n hn hnpos
  intro K π hs hw T hT W hW
  have hL : ∀ θ : U, θ.val ∈ tsupport (fun θ => (π.density θ : ℝ)) →
      (operatorMatrix p (fisherInformation (M.score θ₀)) + e • 1 -
        operatorMatrix p (fisherInformation (M.score θ))).PosSemidef := by
    intro θ hθ
    have hdist : dist θ θ₀ < δ := by
      simpa only [Subtype.dist_eq, dist_eq_norm] using (hw θ.val hθ).trans_lt hn
    have hd := (hnear hdist).le
    rw [dist_eq_norm] at hd
    have hp := loewnerLE_add_id_of_norm_sub_le _ _
      (fisherInformation_positiveSemidefinite (M.score θ₀)).1
      (fisherInformation_positiveSemidefinite (M.score θ)).1 hd
    have hp' := (operatorMatrix_posSemidef_iff _).mpr hp
    have hid : operatorMatrix p (ContinuousLinearMap.id ℝ (E p)) = 1 := by
      change LinearMap.toMatrix _ _ LinearMap.id = _
      exact LinearMap.toMatrix_id _
    simpa only [map_sub, map_add, map_smul, hid] using hp'
  exact (M.sampling_bayesRisk_lower θ₀ hnpos K π hs _ hL T hT W hW).2

/-- Construct the actual root-n priors and apply van Trees uniformly to all
randomized procedures. The prior correction is the fixed matrix R⁻² Jπ;
there are no unverified prior or joint-score certificates in the conclusion. -/
theorem exists_rootN_bayes_lower (M : DQMDensityModel μ U) (θ₀ : U)
    (hI : ContinuousAt (fun θ : U => fisherInformation (M.score θ)) θ₀)
    (π : SmoothPrior p)
    (hs : ∀ θ ∈ tsupport (fun θ => (π.density θ : ℝ)), ‖θ‖ ≤ 1)
    (R : ℝ≥0) (hR : R ≠ 0) {e : ℝ} (he : 0 < e) :
    ∃ πn : ℕ → SmoothPrior p, ∀ᶠ n : ℕ in atTop,
      tsupport (fun θ => ((πn n).density θ : ℝ)) ⊆ U ∧
      (∀ θ ∈ tsupport (fun θ => ((πn n).density θ : ℝ)),
        ‖θ - θ₀.val‖ ≤ (R : ℝ) / Real.sqrt (n : ℝ)) ∧
      (n : ℝ)⁻¹ • operatorMatrix p (fisherInformation (πn n).score) =
        ((R : ℝ)⁻¹ ^ 2) • operatorMatrix p (fisherInformation π.score) ∧
      ∀ (K : Mechanism X Y n) (T : Y → E p), Measurable T →
        ∀ (W : E p →L[ℝ] E p), PositiveSemidefinite W →
        ENNReal.ofReal (finiteInverseLoss (operatorMatrix p W)
          (operatorMatrix p (fisherInformation (M.score θ₀)) + e • 1 +
            ((R : ℝ)⁻¹ ^ 2) • operatorMatrix p (fisherInformation π.score))) ≤
        ENNReal.ofReal (n : ℝ) * ∫⁻ θ, ∫⁻ y, quadraticLoss W θ (T y)
          ∂(K.kernel ∘ₘ iidLaw (μ.withDensity fun x => M.density θ x) n) ∂(πn n).law := by
  obtain ⟨πn, hF, hsupport⟩ := π.exists_rootN_priors hs M.open_domain θ₀ R hR
  have hr : Tendsto (fun n : ℕ => (R : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine ⟨πn, ?_⟩
  filter_upwards [hsupport, M.sampling_bayesRisk_eventually_lower (Y := Y) θ₀ hI _ hr he,
    eventually_gt_atTop (0 : ℕ)] with n hs hn hnpos
  refine ⟨hs.1, hs.2, hF n hnpos, ?_⟩
  intro K T hT W hW
  have hb := hn K (πn n) hs.1 hs.2 T hT W hW
  rwa [hF n hnpos] at hb

end DQMDensityModel
end FormalDP
end

end

section

/-! Transfer of actual smooth-experiment Bayes bounds to the original DQM
experiment's local worst-case quadratic risk. This serves the sampling branch
of `thm:local-minimax`; the original Fisher is not assumed continuous. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Matrix.Norms.Elementwise
namespace FormalDP.CentralDQMDensityModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {p : ℕ} {U : Set (E p)}

/-- One actual smooth comparison model supplies local lower bounds for every
randomized estimator in the original experiment. The center tangent tolerance,
comparison-risk tolerance, and Fisher regularization are independently quantified.
All risks remain extended-valued, and W may be singular or zero. -/
theorem exists_sampling_comparison_lower (M : CentralDQMDensityModel μ U)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (π : SmoothPrior p)
    (hπ : ∀ θ ∈ tsupport (fun θ => (π.density θ : ℝ)), ‖θ‖ ≤ 1)
    (R : ℝ≥0) (hR : R ≠ 0) (η : ℝ) (hη : 0 < η) {ε : ℝ} (hε : 0 < ε) :
    ∃ V : Set (E p), ∃ _hV : IsOpen V, ∃ _hVU : V ⊆ U, ∃ hθ : M.center ∈ V,
      ∃ N : DQMDensityModel μ V,
      ‖N.derivative ⟨M.center, hθ⟩ - M.derivative‖ ≤ η ∧
      ∀ e : ℝ, 0 < e → ∀ᶠ n : ℕ in atTop, ∀ K : EstimatorKernel X n p,
        ENNReal.ofReal (finiteInverseLoss (operatorMatrix p W)
          (operatorMatrix p (fisherInformation (N.score ⟨M.center, hθ⟩)) + e • 1 +
            ((R : ℝ)⁻¹ ^ 2) • operatorMatrix p (fisherInformation π.score))) ≤
        ENNReal.ofReal (n : ℝ) * worstCaseQuadraticRisk
          (fun θ : E p => μ.withDensity fun x => M.density θ x) id K W
          {θ | θ ∈ U ∧ ‖θ - M.center‖ ≤ (R : ℝ) / Real.sqrt (n : ℝ)} + ENNReal.ofReal ε := by
  obtain ⟨V, hV, hVU, hθ, N, hd, _, hI, _, htransfer⟩ :=
    M.exists_smoothDQM_quadratic_risk_transfer W hW R R.coe_nonneg η hη hε
  refine ⟨V, hV, hVU, hθ, N, hd, ?_⟩
  intro e he
  obtain ⟨πn, hbayes⟩ := N.exists_rootN_bayes_lower (Y := E p) ⟨M.center, hθ⟩
    hI.continuousAt π hπ R hR he
  filter_upwards [htransfer, hbayes] with n ht hb
  intro K
  let C := weightedClipMechanism K W M.center (rootNClipRadius W R n)
  let P := fun θ : E p => μ.withDensity fun x => M.density θ x
  let Q := fun θ : E p => μ.withDensity fun x => N.density θ x
  let S := {θ : E p | θ ∈ U ∧ ‖θ - M.center‖ ≤ (R : ℝ) / Real.sqrt (n : ℝ)}
  have hprior : ∀ᵐ θ ∂(πn n).law, θ ∈ tsupport (fun θ => ((πn n).density θ : ℝ)) :=
    prior_ae_mem_of_tsupport_subset (πn n).density (πn n).measurable (Set.Subset.refl _)
  have hv := hb.2.2.2 C id measurable_id W hW
  have hleft : ENNReal.ofReal (finiteInverseLoss (operatorMatrix p W)
      (operatorMatrix p (fisherInformation (N.score ⟨M.center, hθ⟩)) + e • 1 +
        ((R : ℝ)⁻¹ ^ 2) • operatorMatrix p (fisherInformation π.score))) ≤
      ENNReal.ofReal (n : ℝ) * ∫⁻ θ, iidQuadraticRisk Q id C W θ ∂(πn n).law := by
    convert hv using 1
    congr 1
    apply lintegral_congr
    intro θ
    exact iidQuadraticRisk_output Q id C W θ
  apply hleft.trans
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc
    _ ≤ ∫⁻ _ : E p, ENNReal.ofReal (n : ℝ) * worstCaseQuadraticRisk P id K W S +
        ENNReal.ofReal ε ∂(πn n).law := by
      apply lintegral_mono_ae
      filter_upwards [hprior] with θ hsupport
      have hθU : θ ∈ U := hVU (hb.1 hsupport)
      have hlocal := hb.2.1 θ hsupport
      have hcomp := (ht ⟨θ, hθU⟩ hlocal).2 K
      have hw := le_worstCaseQuadraticRisk P id K W S θ ⟨hθU, hlocal⟩
      exact hcomp.trans (add_le_add (mul_le_mul_right hw _) le_rfl)
    _ = _ := by simp [P, S]

/-- Fixed-radius local asymptotic risk lower bound in the original pointwise
DQM experiment. The prior correction makes the inverse nonsingular even when
the original Fisher is singular. No Fisher continuity assumption is added. -/
theorem sampling_fixedRadius_risk_liminf (M : CentralDQMDensityModel μ U)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (π : SmoothPrior p)
    (hπ : ∀ θ ∈ tsupport (fun θ => (π.density θ : ℝ)), ‖θ‖ ≤ 1)
    (R : ℝ≥0) (hR : R ≠ 0) (K : ∀ n, EstimatorKernel X n p) :
    ENNReal.ofReal (finiteInverseLoss (operatorMatrix p W)
      (operatorMatrix p (fisherInformation M.score) +
        ((R : ℝ)⁻¹ ^ 2) • operatorMatrix p (fisherInformation π.score))) ≤
      liminf (fun n : ℕ => ENNReal.ofReal (n : ℝ) * worstCaseQuadraticRisk
        (fun θ : E p => μ.withDensity fun x => M.density θ x) id (K n) W
        {θ | θ ∈ U ∧ ‖θ - M.center‖ ≤ (R : ℝ) / Real.sqrt (n : ℝ)}) atTop := by
  let t := fun k : ℕ => ((k : ℝ) + 1)⁻¹
  have htpos : ∀ k, 0 < t k := fun k => by dsimp [t]; positivity
  have ht : Tendsto t atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let J := ((R : ℝ)⁻¹ ^ 2) • operatorMatrix p (fisherInformation π.score)
  let risk := fun n : ℕ => ENNReal.ofReal (n : ℝ) * worstCaseQuadraticRisk
    (fun θ : E p => μ.withDensity fun x => M.density θ x) id (K n) W
    {θ | θ ∈ U ∧ ‖θ - M.center‖ ≤ (R : ℝ) / Real.sqrt (n : ℝ)}
  have hex : ∀ k, ∃ A : E p →L[ℝ] Lp ℝ 2 μ,
      ‖A - M.derivative‖ ≤ t k ∧
      ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (finiteInverseLoss (operatorMatrix p W)
        (operatorMatrix p ((4 : ℝ) • gram A) + t k • 1 + J)) ≤ risk n + ENNReal.ofReal (t k) := by
    intro k
    obtain ⟨V, _, _, hθ, N, hd, hb⟩ :=
      M.exists_sampling_comparison_lower W hW π hπ R hR (t k) (htpos k) (htpos k)
    refine ⟨N.derivative ⟨M.center, hθ⟩, hd, ?_⟩
    filter_upwards [hb (t k) (htpos k)] with n hn
    have hh := hn (K n)
    rwa [N.fisherInformation_eq_derivative_gram] at hh
  choose A hA hb using hex
  have hAt : Tendsto A atTop (𝓝 (M.derivative)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun k => norm_nonneg _) hA ht
  have hFt : Tendsto (fun k => operatorMatrix p ((4 : ℝ) • gram (A k)) + t k • 1 + J)
      atTop (𝓝 (operatorMatrix p (fisherInformation M.score) + J)) := by
    have hg := (operatorMatrix p).continuous.tendsto
      ((4 : ℝ) • gram (M.derivative)) |>.comp
      ((gram_continuous.tendsto (M.derivative)).comp hAt |>.const_smul (4 : ℝ))
    simpa only [Function.comp_def, zero_smul, add_zero, M.fisherInformation_eq_derivative_gram] using
      (hg.add (ht.smul_const (1 : Matrix (Fin p) (Fin p) ℝ))).add_const J
  have hJ : J.PosDef := π.fisher_posDef.smul (by
    have hr : 0 < (R : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hR)
    positivity)
  have hF : (operatorMatrix p (fisherInformation M.score) + J).PosDef := by
    simpa only [add_comm] using hJ.add_posSemidef
      ((operatorMatrix_posSemidef_iff _).mpr (fisherInformation_positiveSemidefinite _))
  have hCt := ENNReal.continuous_ofReal.tendsto _ |>.comp
    ((finiteInverseLoss_continuousAt (operatorMatrix p W) hF).tendsto.comp hFt)
  obtain ⟨a, ha, hab⟩ := exists_eventual_diagonal _ hb
  have he : Tendsto (fun n => ENNReal.ofReal (t (a n))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.tendsto 0 |>.comp (ht.comp ha)
  have hlim := liminf_le_liminf hab (by isBoundedDefault) (by isBoundedDefault)
  have hCd := hCt.comp ha
  simp only [Function.comp_def] at hCd
  rw [hCd.liminf_eq] at hlim
  have hadd := ENNReal.liminf_add_of_right_tendsto_zero he risk
  change liminf (fun n => risk n + ENNReal.ofReal (t (a n))) atTop = liminf risk atTop at hadd
  rw [hadd] at hlim
  exact hlim

/-- Fixed-radius minimax lower bound for any nonnegative privacy budget sequence.
It follows from the bound for every randomized estimator sequence, without
assuming that any of the minimax infima is attained. -/
theorem sampling_fixedRadius_minimax_lower (M : CentralDQMDensityModel μ U)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (π : SmoothPrior p)
    (hπ : ∀ θ ∈ tsupport (fun θ => (π.density θ : ℝ)), ‖θ‖ ≤ 1)
    (R : ℝ≥0) (hR : R ≠ 0) (ρ : ℕ → ℝ) (hρ : ∀ n, 0 ≤ ρ n) :
    ENNReal.ofReal (finiteInverseLoss (operatorMatrix p W)
      (operatorMatrix p (fisherInformation M.score) +
        ((R : ℝ)⁻¹ ^ 2) • operatorMatrix p (fisherInformation π.score))) ≤
      liminf (fun n : ℕ => ENNReal.ofReal (n : ℝ) * privateMinimaxRisk
        (fun θ : E p => μ.withDensity fun x => M.density θ x) id n (ρ n) W
        {θ | θ ∈ U ∧ ‖θ - M.center‖ ≤ (R : ℝ) / Real.sqrt (n : ℝ)}) atTop := by
  apply (privateMinimax_liminf_iff_sequences _ id ρ hρ W _ (fun n => (n : ℝ)) _).mpr
  intro K
  exact M.sampling_fixedRadius_risk_liminf W hW π hπ R hR (fun n => (K n).val)

/-- Classical sampling lower bound on every expanding root-n window, derived
from the original dominated pointwise DQM model. The radius need not shrink in
ambient coordinates for this lower bound. It applies to every nonnegative
privacy budget sequence because private estimators form a subclass. -/
theorem sampling_expandingWindow_minimax_lower (M : CentralDQMDensityModel μ U)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (hF : PositiveDefinite (fisherInformation M.score))
    (r ρ : ℕ → ℝ) (hρ : ∀ n, 0 ≤ ρ n)
    (hr : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * r n) atTop atTop) :
    ENNReal.ofReal (finiteInverseLoss (operatorMatrix p W)
      (operatorMatrix p (fisherInformation M.score))) ≤
      liminf (fun n : ℕ => ENNReal.ofReal (n : ℝ) * privateMinimaxRisk
        (fun θ : E p => μ.withDensity fun x => M.density θ x) id n (ρ n) W
        {θ | θ ∈ U ∧ ‖θ - M.center‖ ≤ r n}) atTop := by
  obtain ⟨π, hπs⟩ := exists_smoothPrior_supported (p := p)
    (Metric.closedBall_mem_nhds (0 : E p) (by norm_num : (0 : ℝ) < 1))
  have hπ : ∀ θ ∈ tsupport (fun θ => (π.density θ : ℝ)), ‖θ‖ ≤ 1 := by
    intro θ hθ
    simpa only [Metric.mem_closedBall, dist_zero_right] using hπs hθ
  let L := liminf (fun n : ℕ => ENNReal.ofReal (n : ℝ) * privateMinimaxRisk
    (fun θ : E p => μ.withDensity fun x => M.density θ x) id n (ρ n) W
    {θ | θ ∈ U ∧ ‖θ - M.center‖ ≤ r n}) atTop
  have hb : ∀ R : ℝ≥0, R ≠ 0 → ENNReal.ofReal (finiteInverseLoss (operatorMatrix p W)
      (operatorMatrix p (fisherInformation M.score) +
        ((R : ℝ)⁻¹ ^ 2) • operatorMatrix p (fisherInformation π.score))) ≤ L := by
    intro R hR
    apply (M.sampling_fixedRadius_minimax_lower W hW π hπ R hR ρ hρ).trans
    apply liminf_le_liminf _ (by isBoundedDefault) (by isBoundedDefault)
    filter_upwards [hr.eventually_ge_atTop (R : ℝ), eventually_gt_atTop (0 : ℕ)] with n hn hnpos
    apply mul_le_mul_right
    apply privateMinimaxRisk_mono_set
    intro θ hθ
    refine ⟨hθ.1, hθ.2.trans ?_⟩
    apply (div_le_iff₀ (Real.sqrt_pos.mpr (by exact_mod_cast hnpos))).mpr
    simpa only [mul_comm] using hn
  have ht : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹ ^ 2) atTop (𝓝 0) := by
    have ht0 : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [zero_pow (by norm_num : 2 ≠ 0)] using ht0.pow 2
  have hinfo := (tendsto_const_nhds (x := operatorMatrix p (fisherInformation M.score))).add (ht.smul_const (operatorMatrix p (fisherInformation π.score)))
  simp only [zero_smul, add_zero] at hinfo
  have hc := ENNReal.continuous_ofReal.tendsto _ |>.comp
    ((finiteInverseLoss_continuousAt (operatorMatrix p W)
      ((operatorMatrix_posDef_iff _).mpr hF)).tendsto.comp hinfo)
  apply le_of_tendsto hc
  filter_upwards [] with k
  simpa only [Function.comp_def, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one] using
    hb ((k : ℝ≥0) + 1) (by positivity)

end FormalDP.CentralDQMDensityModel
end

end

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
namespace FormalDP.CentralDQMDensityModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {p m : ℕ} {U : Set (E p)}

/-- The fixed root-n Fisher lower bound for every randomized estimator of a
target differentiable at the center. A weighted range lift reduces its affine
part to parameter estimation; uniform first-order remainders vanish before
the fixed radius is sent to infinity. No risk-finiteness, privacy, full-rank
target derivative, or neighbourhood differentiability is assumed. -/
theorem sampling_fixedRadius_target_risk_liminf (M : CentralDQMDensityModel μ U)
    (ψ : E p → E m) (J : E p →L[ℝ] E m) (hψ : HasFDerivAt ψ J M.center)
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    (π : SmoothPrior p)
    (hπ : ∀ θ ∈ tsupport (fun θ => (π.density θ : ℝ)), ‖θ‖ ≤ 1)
    (R : ℝ≥0) (hR : R ≠ 0) (K : ∀ n, EstimatorKernel X n m) :
    ENNReal.ofReal (finiteInverseLoss (operatorMatrix p (pullbackWeight J W))
      (operatorMatrix p (fisherInformation M.score) +
        ((R : ℝ)⁻¹ ^ 2) • operatorMatrix p (fisherInformation π.score))) ≤
      liminf (fun n : ℕ => ENNReal.ofReal (n : ℝ) * worstCaseQuadraticRisk
        (fun θ : E p => μ.withDensity fun x => M.density θ x) ψ (K n) W
        {θ | θ ∈ U ∧ ‖θ - M.center‖ ≤ (R : ℝ) / Real.sqrt (n : ℝ)}) atTop := by
  classical
  let P := fun θ : E p => μ.withDensity fun x => M.density θ x
  let T := fun n : ℕ => {θ : E p | θ ∈ U ∧ ‖θ - M.center‖ ≤ (R : ℝ) / Real.sqrt (n : ℝ)}
  let c := ψ M.center - J M.center
  choose L hL using fun n : ℕ => exists_affine_risk_lift (X := X) (n := n) J hW c
  let K' := fun n => (K n).postprocess (fun z => L n (z-c))
    ((L n).measurable.comp (measurable_id.sub measurable_const))
  let lower := fun n : ℕ => ENNReal.ofReal (n : ℝ) *
    worstCaseQuadraticRisk P id (K' n) (pullbackWeight J W) (T n)
  let risk := fun n : ℕ => ENNReal.ofReal (n : ℝ) * worstCaseQuadraticRisk P ψ (K n) W (T n)
  have hbase := M.sampling_fixedRadius_risk_liminf (pullbackWeight J W)
    (pullbackWeight_positiveSemidefinite J hW) π hπ R hR K'
  apply hbase.trans
  change liminf lower atTop ≤ liminf risk atTop
  let σ := fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹
  have hσ : Tendsto σ atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have he (e : ℝ) (he : 0 < e) : ∀ᶠ n in atTop,
      lower n ≤ ENNReal.ofReal (1+e) * risk n + ENNReal.ofReal (e^2+e) := by
    have hc : 0 < Real.sqrt ‖W‖ + 1 := by positivity
    have hrem := FormalDP.HasFDerivAt.fixedRadius_remainder hψ σ
      (fun n => inv_nonneg.mpr (Real.sqrt_nonneg _)) hσ R.coe_nonneg (div_pos he hc)
    filter_upwards [hrem, eventually_gt_atTop (0 : ℕ)] with n hn hnpos
    have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hnpos)
    have hsn : 0 < σ n := inv_pos.mpr hs
    have htarget (θ : E p) (hθ : θ ∈ T n) :
        weightedNorm W (ψ θ - (c + J θ)) ≤ e * σ n := by
      let u := Real.sqrt (n : ℝ) • (θ - M.center)
      have hu : ‖u‖ ≤ (R : ℝ) := by
        dsimp only [u]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
        exact (mul_le_mul_of_nonneg_left hθ.2 hs.le).trans_eq (by field_simp)
      have hθeq : M.center + σ n • u = θ := by
        simp only [u, σ, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
        abel
      have hr := hn u hu
      have hJ : σ n • J u = J θ - J M.center := by
        rw [← map_smul]
        simp only [u, σ, smul_smul, inv_mul_cancel₀ hs.ne', one_smul, map_sub]
      rw [hθeq, hJ] at hr
      have herr : ψ θ - (c + J θ) = ψ θ - ψ M.center - (J θ - J M.center) := by
        dsimp only [c]; abel
      rw [herr]
      apply (weightedNorm_le_opNorm W _).trans
      apply (mul_le_mul_of_nonneg_left hr (Real.sqrt_nonneg _)).trans
      have hb : Real.sqrt ‖W‖ * (e / (Real.sqrt ‖W‖ + 1)) ≤ e := by
        rw [← mul_div_assoc]
        apply (div_le_iff₀ hc).mpr
        nlinarith
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hb hsn.le
    have hpoint (θ : T n) :
        ENNReal.ofReal (n : ℝ) * iidQuadraticRisk P id (K' n) (pullbackWeight J W) θ.val ≤
        ENNReal.ofReal (1+e) * risk n + ENNReal.ofReal (e^2+e) := by
      haveI : IsProbabilityMeasure (P θ.val) := M.probability ⟨θ.val, θ.property.1⟩
      have hlift := hL n (K n) (iidLaw (P θ.val) n) θ.val
      have hp := quadraticRisk_target_perturbation (K n) (iidLaw (P θ.val) n)
        hW (mul_pos he hsn).le he (htarget θ.val θ.property)
      have hb := mul_le_mul_right (hlift.trans hp) (ENNReal.ofReal (n : ℝ))
      have hcoef : (n : ℝ) * ((1+e⁻¹) * (e*σ n)^2) = e^2+e := by
        dsimp only [σ]
        rw [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
        have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hnpos.ne'
        field_simp
      rw [mul_add, ← mul_assoc, mul_comm (ENNReal.ofReal (n : ℝ))
        (ENNReal.ofReal (1+e)), mul_assoc,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg n), hcoef] at hb
      exact hb.trans (add_le_add (mul_le_mul_right
        (mul_le_mul_right (le_worstCaseQuadraticRisk P ψ (K n) W (T n) θ.val θ.property)
          (ENNReal.ofReal (n : ℝ))) (ENNReal.ofReal (1+e))) le_rfl)
    dsimp only [lower]
    rw [worstCaseQuadraticRisk, ENNReal.mul_iSup]
    exact iSup_le hpoint
  obtain ⟨k, hk, hd⟩ := exists_eventual_diagonal
    (fun j n => lower n ≤ ENNReal.ofReal (1+1/((j : ℝ)+1))*risk n+
      ENNReal.ofReal ((1/((j : ℝ)+1))^2+1/((j : ℝ)+1)))
    (fun j => he _ (by positivity))
  have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hk
  have ha : Tendsto (fun n => ENNReal.ofReal (1+1/((k n : ℝ)+1))) atTop (𝓝 1) := by
    convert! ENNReal.continuous_ofReal.continuousAt.tendsto.comp (ht.const_add 1) using 1
    simp
  have hb : Tendsto (fun n => ENNReal.ofReal ((1/((k n : ℝ)+1))^2+1/((k n : ℝ)+1)))
      atTop (𝓝 0) := by
    convert! ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((ht.pow 2).add ht) using 1
    simp
  have hbound := liminf_le_liminf hd (by isBoundedDefault) (by isBoundedDefault)
  have hadd := ENNReal.liminf_add_of_right_tendsto_zero hb
    (fun n => ENNReal.ofReal (1+1/((k n : ℝ)+1))*risk n)
  change liminf (fun n => ENNReal.ofReal (1+1/((k n : ℝ)+1))*risk n +
    ENNReal.ofReal ((1/((k n : ℝ)+1))^2+1/((k n : ℝ)+1))) atTop = _ at hadd
  rw [hadd] at hbound
  have hmul := ENNReal.liminf_mul_le
    (u := fun n => ENNReal.ofReal (1+1/((k n : ℝ)+1))) (v := risk) (f := atTop)
    (Or.inl (by rw [ha.limsup_eq]; exact one_ne_zero))
    (Or.inl (by rw [ha.limsup_eq]; exact ENNReal.one_ne_top))
  rw [ha.limsup_eq, one_mul] at hmul
  exact hbound.trans hmul
end FormalDP.CentralDQMDensityModel

namespace FormalDP.CentralDQMDensityModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {p m : ℕ} {U : Set (E p)}

/-- Every expanding root-n ball obeys the Fisher lower bound for a general
center-differentiable target. Only fixed windows are used for the target
expansion; no nonlinear remainder assumption is imposed on the expanding
window itself, and its ambient radius need not tend to zero. -/
theorem sampling_expandingWindow_target_risk_liminf (M : CentralDQMDensityModel μ U)
    (ψ : E p → E m) (J : E p →L[ℝ] E m) (hψ : HasFDerivAt ψ J M.center)
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    (hF : PositiveDefinite (fisherInformation M.score))
    (r : ℕ → ℝ) (hr : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * r n) atTop atTop)
    (K : ∀ n, EstimatorKernel X n m) :
    ENNReal.ofReal (finiteInverseLoss (operatorMatrix p (pullbackWeight J W))
      (operatorMatrix p (fisherInformation M.score))) ≤
      liminf (fun n : ℕ => ENNReal.ofReal (n : ℝ) * worstCaseQuadraticRisk
        (fun θ : E p => μ.withDensity fun x => M.density θ x) ψ (K n) W
        {θ | θ ∈ U ∧ ‖θ - M.center‖ ≤ r n}) atTop := by
  obtain ⟨π, hπs⟩ := exists_smoothPrior_supported (p := p)
    (Metric.closedBall_mem_nhds (0 : E p) (by norm_num : (0 : ℝ) < 1))
  have hπ : ∀ θ ∈ tsupport (fun θ => (π.density θ : ℝ)), ‖θ‖ ≤ 1 := by
    intro θ hθ
    simpa only [Metric.mem_closedBall, dist_zero_right] using hπs hθ
  let L := liminf (fun n : ℕ => ENNReal.ofReal (n : ℝ) * worstCaseQuadraticRisk
    (fun θ : E p => μ.withDensity fun x => M.density θ x) ψ (K n) W
    {θ | θ ∈ U ∧ ‖θ - M.center‖ ≤ r n}) atTop
  have hb : ∀ R : ℝ≥0, R ≠ 0 → ENNReal.ofReal (finiteInverseLoss
      (operatorMatrix p (pullbackWeight J W))
      (operatorMatrix p (fisherInformation M.score) +
        ((R : ℝ)⁻¹ ^ 2) • operatorMatrix p (fisherInformation π.score))) ≤ L := by
    intro R hR
    apply (M.sampling_fixedRadius_target_risk_liminf ψ J hψ W hW π hπ R hR K).trans
    apply liminf_le_liminf _ (by isBoundedDefault) (by isBoundedDefault)
    filter_upwards [hr.eventually_ge_atTop (R : ℝ), eventually_gt_atTop (0 : ℕ)] with n hn hnpos
    apply mul_le_mul_right
    apply worstCaseQuadraticRisk_mono_set
    intro θ hθ
    refine ⟨hθ.1, hθ.2.trans ?_⟩
    apply (div_le_iff₀ (Real.sqrt_pos.mpr (by exact_mod_cast hnpos))).mpr
    simpa only [mul_comm] using hn
  have ht : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹ ^ 2) atTop (𝓝 0) := by
    have ht0 : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [zero_pow (by norm_num : 2 ≠ 0)] using ht0.pow 2
  have hinfo := (tendsto_const_nhds (x := operatorMatrix p (fisherInformation M.score))).add
    (ht.smul_const (operatorMatrix p (fisherInformation π.score)))
  simp only [zero_smul, add_zero] at hinfo
  have hc := ENNReal.continuous_ofReal.tendsto _ |>.comp
    ((finiteInverseLoss_continuousAt (operatorMatrix p (pullbackWeight J W))
      ((operatorMatrix_posDef_iff _).mpr hF)).tendsto.comp hinfo)
  apply le_of_tendsto hc
  filter_upwards [] with k
  simpa only [Function.comp_def, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one] using
    hb ((k : ℝ≥0) + 1) (by positivity)
end FormalDP.CentralDQMDensityModel

end


section

/-! Transfer of actual smooth-experiment Bayes bounds to the original DQM
experiment's local worst-case quadratic risk. This serves the sampling branch
of `thm:local-minimax`; the original Fisher is not assumed continuous. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Matrix.Norms.Elementwise
namespace FormalDP.DQMDensityModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {p : ℕ} {U : Set (E p)}

/-- One actual smooth comparison model supplies local lower bounds for every
randomized estimator in the original experiment. The center tangent tolerance,
comparison-risk tolerance, and Fisher regularization are independently quantified.
All risks remain extended-valued, and W may be singular or zero. -/
theorem exists_sampling_comparison_lower (M : DQMDensityModel μ U) (θ₀ : U)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (π : SmoothPrior p)
    (hπ : ∀ θ ∈ tsupport (fun θ => (π.density θ : ℝ)), ‖θ‖ ≤ 1)
    (R : ℝ≥0) (hR : R ≠ 0) (η : ℝ) (hη : 0 < η) {ε : ℝ} (hε : 0 < ε) :
    ∃ V : Set (E p), ∃ _hV : IsOpen V, ∃ _hVU : V ⊆ U, ∃ hθ : θ₀.val ∈ V,
      ∃ N : DQMDensityModel μ V,
      ‖N.derivative ⟨θ₀.val, hθ⟩ - M.derivative θ₀‖ ≤ η ∧
      ∀ e : ℝ, 0 < e → ∀ᶠ n : ℕ in atTop, ∀ K : EstimatorKernel X n p,
        ENNReal.ofReal (finiteInverseLoss (operatorMatrix p W)
          (operatorMatrix p (fisherInformation (N.score ⟨θ₀.val, hθ⟩)) + e • 1 +
            ((R : ℝ)⁻¹ ^ 2) • operatorMatrix p (fisherInformation π.score))) ≤
        ENNReal.ofReal (n : ℝ) * worstCaseQuadraticRisk
          (fun θ : E p => μ.withDensity fun x => M.density θ x) id K W
          {θ | θ ∈ U ∧ ‖θ - θ₀.val‖ ≤ (R : ℝ) / Real.sqrt (n : ℝ)} + ENNReal.ofReal ε := by
  exact (M.toCentralDQM θ₀).exists_sampling_comparison_lower W hW π hπ R hR η hη hε

/-- Fixed-radius local asymptotic risk lower bound in the original pointwise
DQM experiment. The prior correction makes the inverse nonsingular even when
the original Fisher is singular. No Fisher continuity assumption is added. -/
theorem sampling_fixedRadius_risk_liminf (M : DQMDensityModel μ U) (θ₀ : U)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (π : SmoothPrior p)
    (hπ : ∀ θ ∈ tsupport (fun θ => (π.density θ : ℝ)), ‖θ‖ ≤ 1)
    (R : ℝ≥0) (hR : R ≠ 0) (K : ∀ n, EstimatorKernel X n p) :
    ENNReal.ofReal (finiteInverseLoss (operatorMatrix p W)
      (operatorMatrix p (fisherInformation (M.score θ₀)) +
        ((R : ℝ)⁻¹ ^ 2) • operatorMatrix p (fisherInformation π.score))) ≤
      liminf (fun n : ℕ => ENNReal.ofReal (n : ℝ) * worstCaseQuadraticRisk
        (fun θ : E p => μ.withDensity fun x => M.density θ x) id (K n) W
        {θ | θ ∈ U ∧ ‖θ - θ₀.val‖ ≤ (R : ℝ) / Real.sqrt (n : ℝ)}) atTop := by
  exact (M.toCentralDQM θ₀).sampling_fixedRadius_risk_liminf W hW π hπ R hR K

/-- Fixed-radius minimax lower bound for any nonnegative privacy budget sequence.
It follows from the bound for every randomized estimator sequence, without
assuming that any of the minimax infima is attained. -/
theorem sampling_fixedRadius_minimax_lower (M : DQMDensityModel μ U) (θ₀ : U)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (π : SmoothPrior p)
    (hπ : ∀ θ ∈ tsupport (fun θ => (π.density θ : ℝ)), ‖θ‖ ≤ 1)
    (R : ℝ≥0) (hR : R ≠ 0) (ρ : ℕ → ℝ) (hρ : ∀ n, 0 ≤ ρ n) :
    ENNReal.ofReal (finiteInverseLoss (operatorMatrix p W)
      (operatorMatrix p (fisherInformation (M.score θ₀)) +
        ((R : ℝ)⁻¹ ^ 2) • operatorMatrix p (fisherInformation π.score))) ≤
      liminf (fun n : ℕ => ENNReal.ofReal (n : ℝ) * privateMinimaxRisk
        (fun θ : E p => μ.withDensity fun x => M.density θ x) id n (ρ n) W
        {θ | θ ∈ U ∧ ‖θ - θ₀.val‖ ≤ (R : ℝ) / Real.sqrt (n : ℝ)}) atTop := by
  exact (M.toCentralDQM θ₀).sampling_fixedRadius_minimax_lower W hW π hπ R hR ρ hρ

/-- Classical sampling lower bound on every expanding root-n window, derived
from the original dominated pointwise DQM model. The radius need not shrink in
ambient coordinates for this lower bound. It applies to every nonnegative
privacy budget sequence because private estimators form a subclass. -/
theorem sampling_expandingWindow_minimax_lower (M : DQMDensityModel μ U) (θ₀ : U)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (hF : PositiveDefinite (fisherInformation (M.score θ₀)))
    (r ρ : ℕ → ℝ) (hρ : ∀ n, 0 ≤ ρ n)
    (hr : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * r n) atTop atTop) :
    ENNReal.ofReal (finiteInverseLoss (operatorMatrix p W)
      (operatorMatrix p (fisherInformation (M.score θ₀)))) ≤
      liminf (fun n : ℕ => ENNReal.ofReal (n : ℝ) * privateMinimaxRisk
        (fun θ : E p => μ.withDensity fun x => M.density θ x) id n (ρ n) W
        {θ | θ ∈ U ∧ ‖θ - θ₀.val‖ ≤ r n}) atTop := by
  exact (M.toCentralDQM θ₀).sampling_expandingWindow_minimax_lower W hW hF r ρ hρ hr

end FormalDP.DQMDensityModel
end

end

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
namespace FormalDP.DQMDensityModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {p m : ℕ} {U : Set (E p)}

/-- The fixed root-n Fisher lower bound for every randomized estimator of a
target differentiable at the center. A weighted range lift reduces its affine
part to parameter estimation; uniform first-order remainders vanish before
the fixed radius is sent to infinity. No risk-finiteness, privacy, full-rank
target derivative, or neighbourhood differentiability is assumed. -/
theorem sampling_fixedRadius_target_risk_liminf (M : DQMDensityModel μ U) (θ₀ : U)
    (ψ : E p → E m) (J : E p →L[ℝ] E m) (hψ : HasFDerivAt ψ J θ₀.val)
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    (π : SmoothPrior p)
    (hπ : ∀ θ ∈ tsupport (fun θ => (π.density θ : ℝ)), ‖θ‖ ≤ 1)
    (R : ℝ≥0) (hR : R ≠ 0) (K : ∀ n, EstimatorKernel X n m) :
    ENNReal.ofReal (finiteInverseLoss (operatorMatrix p (pullbackWeight J W))
      (operatorMatrix p (fisherInformation (M.score θ₀)) +
        ((R : ℝ)⁻¹ ^ 2) • operatorMatrix p (fisherInformation π.score))) ≤
      liminf (fun n : ℕ => ENNReal.ofReal (n : ℝ) * worstCaseQuadraticRisk
        (fun θ : E p => μ.withDensity fun x => M.density θ x) ψ (K n) W
        {θ | θ ∈ U ∧ ‖θ - θ₀.val‖ ≤ (R : ℝ) / Real.sqrt (n : ℝ)}) atTop := by
  exact (M.toCentralDQM θ₀).sampling_fixedRadius_target_risk_liminf ψ J hψ W hW π hπ R hR K

end FormalDP.DQMDensityModel

namespace FormalDP.DQMDensityModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {p m : ℕ} {U : Set (E p)}

/-- Every expanding root-n ball obeys the Fisher lower bound for a general
center-differentiable target. Only fixed windows are used for the target
expansion; no nonlinear remainder assumption is imposed on the expanding
window itself, and its ambient radius need not tend to zero. -/
theorem sampling_expandingWindow_target_risk_liminf (M : DQMDensityModel μ U) (θ₀ : U)
    (ψ : E p → E m) (J : E p →L[ℝ] E m) (hψ : HasFDerivAt ψ J θ₀.val)
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    (hF : PositiveDefinite (fisherInformation (M.score θ₀)))
    (r : ℕ → ℝ) (hr : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * r n) atTop atTop)
    (K : ∀ n, EstimatorKernel X n m) :
    ENNReal.ofReal (finiteInverseLoss (operatorMatrix p (pullbackWeight J W))
      (operatorMatrix p (fisherInformation (M.score θ₀)))) ≤
      liminf (fun n : ℕ => ENNReal.ofReal (n : ℝ) * worstCaseQuadraticRisk
        (fun θ : E p => μ.withDensity fun x => M.density θ x) ψ (K n) W
        {θ | θ ∈ U ∧ ‖θ - θ₀.val‖ ≤ r n}) atTop := by
  exact (M.toCentralDQM θ₀).sampling_expandingWindow_target_risk_liminf ψ J hψ W hW hF r hr K

end FormalDP.DQMDensityModel

end
