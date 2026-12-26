import FormalDP.Papers.PreciseEfficiency.Contraction.PrivacyDominated.Information
import FormalDP.LinearAlgebra.Operators
import FormalDP.Statistics.Scores.Conditional
import FormalDP.Statistics.Scores.Transport.ConditionalScore
import FormalDP.Privacy.ZCDP
import FormalDP.Statistics.DQM.Markov

/-!
# Papers / PreciseEfficiency / Contraction / PrivacyDominated / DQM

Output score stability yields Fisher information bounds that include the zero-budget case.
-/

section

/-! L¹ stability of actual private output score operators and Fisher information.
The same mechanism and input law are used on both sides. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace FormalDP
/-- On a finite transition scale, the exact density diameter has limit 2lam after
multiplication by sample size. No mechanism enters this limit. -/
theorem densityDiameterBound_transition_tendsto {ρ : ℕ → ℝ} {lam : ℝ}
    (hρ : Filter.Tendsto ρ Filter.atTop (nhdsWithin 0 (Set.Ioi 0)))
    (hnρ : Filter.Tendsto (fun n : ℕ => (n : ℝ) * ρ n) Filter.atTop (nhds lam)) :
    Filter.Tendsto (fun n : ℕ => (n : ℝ) * densityDiameterBound (ρ n))
      Filter.atTop (nhds (2 * lam)) := by
  have h := (hnρ.const_mul 2).mul ((privacyContractionFactor_tendsto.comp hρ).pow 2)
  simp only [one_pow, mul_one] at h
  apply h.congr'
  filter_upwards [hρ.eventually self_mem_nhdsWithin] with n hn
  rw [← privacyContractionFactor_identity hn]
  simp only [Function.comp_apply]
  ring

variable {X Y : Type*} [mX : MeasurableSpace X] [MeasurableSpace Y]
  {P : Measure X} [IsProbabilityMeasure P] {p n : ℕ}
local instance (Q : Measure Y) : MeasurableSpace (Lp ℝ 2 Q) := borel _
local instance (Q : Measure Y) : BorelSpace (Lp ℝ 2 Q) := ⟨rfl⟩
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩

/-- The output-score discrepancy is controlled by the input L¹ discrepancy, with a
budget-only density-diameter certificate and no mechanism-dependent constant. -/
theorem privateOutputScore_sub_norm_le [MeasurableSpace.CountablyGenerated Y] (M : Mechanism X Y n) (s t : Score P p)
    {ρ : ℝ} (hρ : 0 < ρ) (hM : IsZCDP M ρ) :
    ‖scoreDirectionOperator (kernelScore (iidScore s n) M.kernel) -
      scoreDirectionOperator (kernelScore (iidScore t n) M.kernel)‖ ≤
        ((n : ℝ) * Real.sqrt (densityDiameterBound ρ)) * ∫ x, ‖s.toFun x - t.toFun x‖ ∂P := by
  rw [privateAverageStatistic_operator M s hρ hM, privateAverageStatistic_operator M t hρ hM]
  erw [← smul_sub]
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left
    (scoreOperator_sub_norm_le s t (privateAverageStatistic (P := P) M hρ hM)) (by positivity)

/-- Actual output Fisher information is stable in the same L¹ score discrepancy. -/
theorem privateFisher_sub_norm_le_countable [MeasurableSpace.CountablyGenerated Y] (M : Mechanism X Y n) (s t : Score P p)
    {ρ : ℝ} (hρ : 0 < ρ) (hM : IsZCDP M ρ) :
    ‖fisherInformation (kernelScore (iidScore s n) M.kernel) -
      fisherInformation (kernelScore (iidScore t n) M.kernel)‖ ≤
        ((n : ℝ)^2 * densityDiameterBound ρ) * (scoreNormMean s + scoreNormMean t) *
          ∫ x, ‖s.toFun x - t.toFun x‖ ∂P := by
  rw [privateAverageStatistic_fisher M s hρ hM, privateAverageStatistic_fisher M t hρ hM]
  erw [← smul_sub]
  rw [norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (sq_nonneg _) (densityDiameterBound_pos hρ).le)]
  rw [mul_assoc ((n : ℝ)^2 * densityDiameterBound ρ) (scoreNormMean s + scoreNormMean t)]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sq_nonneg _) (densityDiameterBound_pos hρ).le)
  apply (gram_sub_norm_le _ _).trans
  apply mul_le_mul
  · exact add_le_add (scoreOperator_norm_le s _) (scoreOperator_norm_le t _)
  · exact scoreOperator_sub_norm_le s t _
  · exact norm_nonneg _
  · exact add_nonneg (scoreNormMean_nonneg s) (scoreNormMean_nonneg t)

/-- Two actual released scores form a finite-dimensional sufficient observation
for their Fisher operators. Thus the same stability bound holds on arbitrary outputs. -/
theorem privateFisher_sub_norm_le (M : Mechanism X Y n) (s t : Score P p)
    {ρ : ℝ} (hρ : 0 < ρ) (hM : IsZCDP M ρ) :
    ‖fisherInformation (kernelScore (iidScore s n) M.kernel) -
      fisherInformation (kernelScore (iidScore t n) M.kernel)‖ ≤
        ((n : ℝ)^2 * densityDiameterBound ρ) * (scoreNormMean s + scoreNormMean t) *
          ∫ x, ‖s.toFun x - t.toFun x‖ ∂P := by
  let f : Y → E p × E p := fun y =>
    ((kernelScore (iidScore s n) M.kernel).toFun y, (kernelScore (iidScore t n) M.kernel).toFun y)
  have hf : Measurable f := ((kernelScore_stronglyMeasurable (iidScore s n) M.kernel).prodMk
    (kernelScore_stronglyMeasurable (iidScore t n) M.kernel)).measurable
  let N := M.postprocess f hf
  have hs := kernelScore_fisher_of_recover (iidScore s n) M.kernel N.kernel f hf rfl
    Prod.fst measurable_fst.stronglyMeasurable (fun _ => rfl)
  have ht := kernelScore_fisher_of_recover (iidScore t n) M.kernel N.kernel f hf rfl
    Prod.snd measurable_snd.stronglyMeasurable (fun _ => rfl)
  have h := privateFisher_sub_norm_le_countable N s t hρ (hM.postprocess M f hf)
  rwa [hs, ht] at h

/-- Normalization by n leaves the transition-scale multiplier n times the squared diameter. -/
theorem privateFisher_normalized_sub_norm_le (M : Mechanism X Y n) (s t : Score P p)
    {ρ : ℝ} (hρ : 0 < ρ) (hM : IsZCDP M ρ) :
    ‖(n : ℝ)⁻¹ • (fisherInformation (kernelScore (iidScore s n) M.kernel) -
      fisherInformation (kernelScore (iidScore t n) M.kernel))‖ ≤
        ((n : ℝ) * densityDiameterBound ρ) * (scoreNormMean s + scoreNormMean t) *
          ∫ x, ‖s.toFun x - t.toFun x‖ ∂P := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h := mul_le_mul_of_nonneg_left (privateFisher_sub_norm_le M s t hρ hM)
    (show 0 ≤ (n : ℝ)⁻¹ by positivity)
  have hn : (n : ℝ)⁻¹ * (n : ℝ)^2 = n := by
    by_cases hn : (n : ℝ) = 0
    · simp [hn]
    · field_simp
  calc
    _ ≤ _ := h
    _ = _ := by rw [← mul_assoc, ← mul_assoc, ← mul_assoc, hn]

/-- Conditioning the input score costs at most twice its first absolute moment times
the actual conditional residual; all constants remain uniform over private mechanisms. -/
theorem privateFisher_conditional_sub_norm_le (M : Mechanism X Y n) (s : Score P p)
    (m : Set.Iic mX) {ρ : ℝ} (hρ : 0 < ρ) (hM : IsZCDP M ρ) :
    ‖(n : ℝ)⁻¹ • (fisherInformation (kernelScore (iidScore s n) M.kernel) -
      fisherInformation (kernelScore (iidScore (conditionalScore s m.property) n) M.kernel))‖ ≤
        ((n : ℝ) * densityDiameterBound ρ) * (2 * scoreNormMean s) *
          ∫ x, ‖s.toFun x - P[s.toFun | m.val] x‖ ∂P := by
  have h := privateFisher_normalized_sub_norm_le (mX := mX) M s (conditionalScore s m.property) hρ hM
  have ht : scoreNormMean (conditionalScore s m.property) ≤ scoreNormMean s :=
    integral_norm_condExp_le (mX := mX) m.property s.toFun
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (integral_nonneg fun _ => norm_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Nat.cast_nonneg _) (densityDiameterBound_pos hρ).le)
  linarith

end FormalDP
end

end

section

/-! Zero-budget Fisher endpoint and nonnegative-budget region representation. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
namespace FormalDP
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace.CountablyGenerated Y] {P : Measure X} [IsProbabilityMeasure P] {p n : ℕ}

/-- A zero-budget record operator vanishes because its density statistic is constant. -/
theorem privateRecordScoreOperator_zeroBudget (M : Mechanism X Y n) (s : Score P p)
    (hM : IsZCDP M 0) (i : Fin n) :
    privateRecordScoreOperator M s (by norm_num) hM i = 0 := by
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure P
  apply ContinuousLinearMap.ext
  intro a
  change (∫ x, ⟪s.toFun x, a⟫ •
    (fixedRecordDensityL2 (P := P) M (by norm_num) hM i).toFun x ∂P) = 0
  simp_rw [fixedRecordDensityL2_eq_zeroBudget M hM i _ x₀]
  rw [integral_smul_const, score_mean_inner, zero_smul]

/-- Zero privacy budget yields exactly zero released Fisher information. -/
theorem privateFisher_zeroBudget (M : Mechanism X Y n) (s : Score P p)
    (hM : IsZCDP M 0) :
    fisherInformation (kernelScore (iidScore s n) M.kernel) = 0 := by
  rw [← scoreDirectionOperator_gram, ← privateRecordScoreOperator_sum M s (by norm_num) hM]
  simp_rw [privateRecordScoreOperator_zeroBudget M s hM]
  simp

/-- The common-factor representation covers the full nonnegative-budget range. -/
theorem privateFisher_diameterInformationRegion_nonneg (M : Mechanism X Y n) (s : Score P p)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hM : IsZCDP M ρ) :
    ∃ J ∈ diameterInformationRegion s,
      fisherInformation (kernelScore (iidScore s n) M.kernel) =
        (2 * ρ * (n : ℝ)^2 * privacyContractionFactor ρ ^ 2) • J := by
  rcases eq_or_lt_of_le hρ with he | hp
  · subst ρ
    refine ⟨0, subset_closure (zero_mem_diameterInformationGenerators s), ?_⟩
    rw [privateFisher_zeroBudget M s hM]
    exact (smul_zero (A := E p →L[ℝ] E p)
      (2 * (0 : ℝ) * (n : ℝ)^2 * privacyContractionFactor 0 ^ 2)).symm
  · exact privateFisher_diameterInformationRegion M s hp hM
/-- Both trace bounds also include the zero-budget endpoint. -/
theorem privateFisher_trace_contraction_nonneg (M : Mechanism X Y n) (s : Score P p)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hM : IsZCDP M ρ) :
    (Matrix.trace (operatorMatrix p (fisherInformation (kernelScore (iidScore s n) M.kernel))) ≤
      (2 * ρ * (n : ℝ)^2 * privacyContractionFactor ρ ^ 2) * traceInformationEnvelope s) ∧
    (Matrix.trace (operatorMatrix p (fisherInformation (kernelScore (iidScore s n) M.kernel))) ≤
      (ρ * (n : ℝ)^2 * privacyContractionFactor ρ ^ 2 / 2) *
        Matrix.trace (operatorMatrix p (fisherInformation s))) := by
  rcases eq_or_lt_of_le hρ with he | hp
  · subst ρ
    simp [privateFisher_zeroBudget M s hM]
  · exact privateFisher_trace_contraction M s hp hM
end FormalDP
end

end

section

/-! Model-level private information contraction on one actual output DQM experiment. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace FormalDP
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace.CountablyGenerated Y] {μ : Measure X} [SigmaFinite μ]
  {p n : ℕ} {U : Set (E p)}
namespace DQMDensityModel

/-- One output model, independent of the subsequently quantified budget and parameter,
realizes the true iid release law, a constructed jointly measurable score version,
an intrinsically measurable Fisher field, and both matrix and trace contraction bounds. -/
theorem exists_privateIIDOutput_information (M : DQMDensityModel μ U)
    (A : Mechanism X Y n) (θ₀ : U) :
    ∃ N : DQMDensityModel (((iidLaw μ n).toFinite ⊗ₘ A.kernel).map Prod.snd) U,
      (∀ θ : U, (((iidLaw μ n).toFinite ⊗ₘ A.kernel).map Prod.snd).withDensity
        (fun y => (N.density θ.val y : ENNReal)) =
          A.kernel ∘ₘ iidLaw (μ.withDensity (fun x => (M.density θ.val x : ENNReal))) n) ∧
      StronglyMeasurable (fun θ : U => fisherInformation (N.score θ)) ∧
      Measurable (fun z : U × Y => (N.score z.1).toFun z.2) ∧
      (∀ ρ : ℝ, 0 ≤ ρ → IsZCDP A ρ → ∀ θ : U,
        (∃ J ∈ diameterInformationRegion (M.score θ), fisherInformation (N.score θ) =
          (2 * ρ * (n : ℝ)^2 * privacyContractionFactor ρ ^ 2) • J) ∧
        (Matrix.trace (operatorMatrix p (fisherInformation (N.score θ))) ≤
          (2 * ρ * (n : ℝ)^2 * privacyContractionFactor ρ ^ 2) *
            traceInformationEnvelope (M.score θ)) ∧
        (Matrix.trace (operatorMatrix p (fisherInformation (N.score θ))) ≤
          (ρ * (n : ℝ)^2 * privacyContractionFactor ρ ^ 2 / 2) *
            Matrix.trace (operatorMatrix p (fisherInformation (M.score θ))))) := by
  obtain ⟨N, hl, hf⟩ := M.exists_iidKernelOutput_fisher A.kernel θ₀
  obtain ⟨N', hd, hm, hF⟩ := N.exists_jointScore_model
  refine ⟨N', ?_, N'.fisherInformation_stronglyMeasurable, hm, ?_⟩
  · intro θ
    rw [hd]
    exact hl θ
  · intro ρ hρ hA θ
    rw [hF θ, hf θ]
    exact ⟨privateFisher_diameterInformationRegion_nonneg A (M.score θ) hρ hA,
      privateFisher_trace_contraction_nonneg A (M.score θ) hρ hA⟩
end DQMDensityModel
end FormalDP
end

end
