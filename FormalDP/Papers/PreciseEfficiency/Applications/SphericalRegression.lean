import FormalDP.Papers.PreciseEfficiency.Reductions.Spherical

/-!
# Other factorized spherical regression models

`subsec:regression-explicit-constants`: the design is R U with independent
radius and uniform direction, and the actual score is A times the design with
A independent of the design. No independence of A from an unobserved direction
at zero radius, nor a particular noise family, is added.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology RealInnerProductSpace
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {p : ℕ}

/-- Exact privacy and interior constants for the remaining regression family,
including a unique threshold and a globally valid attaining statistic. -/
theorem sphericalRegression_constants (s : Score μ p)
    {A R : X → ℝ} {D U : X → E p}
    (hA : AEMeasurable A μ) (hR : AEMeasurable R μ) (hD : AEMeasurable D μ)
    (hU : HasLaw U (uniformSphereLaw p) μ) (hRU : IndepFun R U μ)
    (hDesign : D =ᵐ[μ] fun x => R x • U x) (hInd : IndepFun A D μ)
    (hScore : s.toFun =ᵐ[μ] fun x => A x • D x)
    (hsecond : 0 < ∫ x, ‖s.toFun x‖^2 ∂μ) :
    (∫ x, ‖s.toFun x‖ ∂μ) = (∫ x, |A x| ∂μ)*(∫ x, ‖D x‖ ∂μ) ∧
    privateEfficiencyConstant s (1 : Matrix (Fin p) (Fin p) ℝ) =
      ENNReal.ofReal (2*(p : ℝ)^3/((∫ x, |A x| ∂μ)*(∫ x, ‖D x‖ ∂μ))^2) ∧
    ∀ {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1),
      (∃! t : ℝ, 0 < t ∧ (∫ x, max ((|A x| *‖D x‖)/t-1) 0 ∂μ) = 2*(p : ℝ)*(1-β)/β) ∧
      ∃ (t : ℝ) (ht : 0 < t),
        (∫ x, max ((|A x| *‖D x‖)/t-1) 0 ∂μ) = 2*(p : ℝ)*(1-β)/β ∧
        unifiedEfficiencyConstant s (1 : Matrix (Fin p) (Fin p) ℝ) ⟨hβ0.le, hβ1.le⟩ =
          ENNReal.ofReal (β*(p : ℝ)^2/(∫ x, (|A x| *‖D x‖)*min (|A x| *‖D x‖) t ∂μ)) ∧
        extendedInverseLoss (1 : Matrix (Fin p) (Fin p) ℝ)
          (unifiedStatisticInformation s (clippedScoreStatistic s t ht) ⟨hβ0.le, hβ1.le⟩) =
          unifiedEfficiencyConstant s (1 : Matrix (Fin p) (Fin p) ℝ) ⟨hβ0.le, hβ1.le⟩ := by
  have hSphere (G : E p ≃ₗᵢ[ℝ] E p) : IdentDistrib D (fun x => G (D x)) μ μ := by
    have he := IdentDistrib.of_ae_eq hD hDesign
    exact he.trans ((independent_smul_uniformSphere_identDistrib hR hU hRU G).trans
      (he.comp G.continuous.measurable).symm)
  have hs := independentScalarScore_isSpherical s hA hInd hSphere hScore
  have hm := independentScalarScore_norm_mean s hA hD hInd hScore
  refine ⟨hm, ?_, ?_⟩
  · rw [spherical_privateEfficiencyConstant s hs hsecond, hm]
  · intro β hβ0 hβ1
    have hn : (fun x => ‖s.toFun x‖) =ᵐ[μ] fun x => |A x| *‖D x‖ := by
      filter_upwards [hScore] with x hx
      rw [hx, norm_smul, Real.norm_eq_abs]
    have he (f : ℝ → ℝ) : (∫ x, f ‖s.toFun x‖ ∂μ) = ∫ x, f (|A x| *‖D x‖) ∂μ :=
      integral_congr_ae (hn.fun_comp f)
    constructor
    · have hc : 0 < 2*(p : ℝ)*(1-β)/β :=
        div_pos (mul_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr (s.pos_dimension_of_secondMoment hsecond)))
          (sub_pos.mpr hβ1)) hβ0
      have hu := existsUnique_radial_threshold_of_secondMoment s.memLp.norm
        (Eventually.of_forall (fun _ => norm_nonneg _)) hsecond hc
      have ht (t : ℝ) := he (fun r => max (r/t-1) 0)
      simpa only [ht] using hu
    · obtain ⟨t, ht, htail, hc, hopt⟩ := exists_spherical_clipped_optimum s hs hsecond hβ0 hβ1
      rw [he (fun r => max (r/t-1) 0)] at htail
      rw [he (fun r => r*min r t)] at hc
      exact ⟨t, ht, htail, hc, hopt⟩

/-- `tab:exact-constants`: The spherical-design Logistic table row, under the manuscript's factorized
null-score assumptions; no Gaussian-design assumption is introduced. -/
theorem sphericalLogisticRegression_privateConstant (s : Score μ p)
    {B : X → Bool} {R : X → ℝ} {D U : X → E p}
    (hB : AEMeasurable B μ) (hR : AEMeasurable R μ) (hD : AEMeasurable D μ)
    (hU : HasLaw U (uniformSphereLaw p) μ) (hRU : IndepFun R U μ)
    (hDesign : D =ᵐ[μ] fun x => R x • U x) (hInd : IndepFun B D μ)
    (hScore : s.toFun =ᵐ[μ] fun x => (if B x then (1/2 : ℝ) else -1/2) • D x)
    (hsecond : 0 < ∫ x, ‖s.toFun x‖^2 ∂μ) :
    privateEfficiencyConstant s (1 : Matrix (Fin p) (Fin p) ℝ) =
      ENNReal.ofReal (8*(p : ℝ)^3/(∫ x, ‖D x‖ ∂μ)^2) := by
  let f : Bool → ℝ := fun b => if b then 1/2 else -1/2
  have hf : Measurable f := measurable_of_finite _
  have hA : AEMeasurable (fun x => f (B x)) μ := hf.comp_aemeasurable hB
  have hi : IndepFun (fun x => f (B x)) D μ := by
    simpa only [Function.comp_def, id_eq] using hInd.comp hf measurable_id
  have hh := (sphericalRegression_constants s hA hR hD hU hRU hDesign hi hScore hsecond).2.1
  have ha : (∫ x, |f (B x)| ∂μ) = (1/2 : ℝ) := by
    have he (x : X) : |f (B x)| = (1/2 : ℝ) := by cases B x <;> norm_num [f]
    simp only [he, integral_const, probReal_univ, one_smul]
  rw [ha] at hh
  rw [hh]
  congr 1
  simp only [mul_pow, div_eq_mul_inv, mul_inv_rev, inv_pow]
  ring

end FormalDP
