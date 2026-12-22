import FormalDP.PrivateStatistics.Risk.ScalarProfileLocationMinimax
import FormalDP.Probability.Gaussian

/-!
# Gaussian scalar location specialization

This file records the Gaussian input specialization of the scalar location
profile problem.  The input variance and the universal profile noise moment
are kept separate, and the finite-transition normalization is expressed by
the square-root scale `Real.sqrt (1 + λ)`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology NNReal

namespace FormalDP

/- The Gaussian law used by the scalar location experiment. -/
noncomputable def gaussianLocationProbabilityMeasure
    (lam v : ℝ≥0) : ProbabilityMeasure ℝ :=
  ⟨gaussianReal 0 (lam * v), inferInstance⟩

@[simp] theorem gaussianLocationProbabilityMeasure_coe
    (lam v : ℝ≥0) :
    (gaussianLocationProbabilityMeasure lam v : Measure ℝ) =
      gaussianReal 0 (lam * v) := rfl

theorem gaussianLocationProbabilityMeasure_secondMoment
    (lam v : ℝ≥0) :
    probabilityMeasureRealSecondMoment
        (gaussianLocationProbabilityMeasure lam v) =
      (lam * v : ℝ≥0∞) := by
  unfold probabilityMeasureRealSecondMoment
  rw [gaussianLocationProbabilityMeasure_coe, centeredGaussian_lintegral_sq]
  rw [ENNReal.coe_mul]

theorem gaussianLocationProbabilityMeasure_mean
    (lam v : ℝ≥0) :
    ∫ x : ℝ, x ∂(gaussianLocationProbabilityMeasure lam v : Measure ℝ) = 0 := by
  rw [gaussianLocationProbabilityMeasure_coe]
  exact integral_id_gaussianReal

theorem gaussianLocationProbabilityMeasure_smallBall
    (lam v : ℝ≥0) {r : ℝ} (hr : 0 < r) :
    0 < (gaussianLocationProbabilityMeasure lam v : Measure ℝ)
      {x : ℝ | |x| ≤ r} := by
  rw [gaussianLocationProbabilityMeasure_coe]
  exact centeredGaussian_smallBall_pos (lam * v) hr

/- The notation `sqrt λ G_v` used in the Gaussian local experiment is the
Gaussian law above. -/
theorem gaussianLocationProbabilityMeasure_eq_sqrt_map
    (lam v : ℝ≥0) :
    (gaussianReal 0 v).map (fun x : ℝ => Real.sqrt (lam : ℝ) * x) =
      (gaussianLocationProbabilityMeasure lam v : Measure ℝ) := by
  rw [gaussianLocationProbabilityMeasure_coe]
  exact centeredGaussian_map_sqrt_mul lam v

theorem gaussianLocationRisk_eq_sqrt_input
    {κ : ℝ} (K : ProfileKernel κ ℝ ℝ) (lam v : ℝ≥0) (a u : ℝ) :
    ProfileKernel.scalarScaledLocationRisk K
        (gaussianReal 0 (lam * v)) a u =
      ProfileKernel.scalarScaledLocationRisk K
        ((gaussianReal 0 v).map (fun x : ℝ => Real.sqrt (lam : ℝ) * x)) a u := by
  rw [centeredGaussian_map_sqrt_mul]

theorem gaussianScaledCanonical_kernel_apply
    {κ : ℝ} (A : ScalarSymmetricAtomlessAdditiveProfile κ)
    (lam : ℝ≥0) (x : ℝ) :
    (A.kernel.postprocess
      (fun z => z / Real.sqrt (1 + (lam : ℝ))) (by fun_prop)).kernel x =
      A.noise.map (fun z : ℝ =>
        (x + z) / Real.sqrt (1 + (lam : ℝ))) := by
  rw [ProfileKernel.postprocess_kernel, A.additive x]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1

/- Exact scalar location minimax value for a centered Gaussian input. -/
theorem gaussianLocationMinimaxRisk_eq
    {κ : ℝ} (lam v : ℝ≥0) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (_hlam : 0 < lam) :
    scalarLocationMinimaxRisk κ (gaussianLocationProbabilityMeasure lam v) =
      ENNReal.ofReal ((lam : ℝ) * (v : ℝ)) +
        ENNReal.ofReal (scalarProfileMoment κ) := by
  let P : ProbabilityMeasure ℝ := gaussianLocationProbabilityMeasure lam v
  have hP2 : probabilityMeasureRealSecondMoment P ≠ ∞ := by
    rw [show P = gaussianLocationProbabilityMeasure lam v by rfl,
      gaussianLocationProbabilityMeasure_secondMoment]
    exact ENNReal.coe_ne_top
  have hPmean : ∫ x : ℝ, x ∂(P : Measure ℝ) = 0 := by
    exact gaussianLocationProbabilityMeasure_mean lam v
  have hPball : ∀ r : ℝ, 0 < r →
      0 < (P : Measure ℝ) {x : ℝ | |x| ≤ r} := by
    intro r hr
    simpa [P] using gaussianLocationProbabilityMeasure_smallBall lam v hr
  have h := scalarLocationMinimaxRisk_eq P hκ hκ1 hP2 hPmean hPball
  rw [show P = gaussianLocationProbabilityMeasure lam v by rfl] at h
  rw [gaussianLocationProbabilityMeasure_secondMoment] at h
  simpa [ENNReal.coe_mul] using h

/- The same Gaussian value after the finite-transition normalization
`a = sqrt (1 + λ)`.  The infimum and supremum are those in
`scalarScaledLocationMinimaxRisk`, hence range over all profile kernels and
all real normalized locations. -/
theorem gaussianScaledLocationMinimaxRisk_eq
    {κ : ℝ} (lam v : ℝ≥0) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hlam : 0 < lam) :
    scalarScaledLocationMinimaxRisk κ
        (gaussianLocationProbabilityMeasure lam v)
        (Real.sqrt (1 + (lam : ℝ))) =
      (ENNReal.ofReal ((lam : ℝ) * (v : ℝ)) +
        ENNReal.ofReal (scalarProfileMoment κ)) /
        ENNReal.ofReal (1 + (lam : ℝ)) := by
  let P : ProbabilityMeasure ℝ := gaussianLocationProbabilityMeasure lam v
  have hP2 : probabilityMeasureRealSecondMoment P ≠ ∞ := by
    rw [show P = gaussianLocationProbabilityMeasure lam v by rfl,
      gaussianLocationProbabilityMeasure_secondMoment]
    exact ENNReal.coe_ne_top
  have hPmean : ∫ x : ℝ, x ∂(P : Measure ℝ) = 0 := by
    exact gaussianLocationProbabilityMeasure_mean lam v
  have hPball : ∀ r : ℝ, 0 < r →
      0 < (P : Measure ℝ) {x : ℝ | |x| ≤ r} := by
    intro r hr
    simpa [P] using gaussianLocationProbabilityMeasure_smallBall lam v hr
  have ha : Real.sqrt (1 + (lam : ℝ)) ≠ 0 := by
    exact ne_of_gt (Real.sqrt_pos.2 (by positivity))
  have h := scalarScaledLocationMinimaxRisk_eq P
    (Real.sqrt (1 + (lam : ℝ))) ha hκ hκ1 hP2 hPmean hPball
  have ha2 : (Real.sqrt (1 + (lam : ℝ))) ^ 2 = 1 + (lam : ℝ) := by
    rw [Real.sq_sqrt]
    positivity
  rw [show P = gaussianLocationProbabilityMeasure lam v by rfl] at h
  rw [gaussianLocationProbabilityMeasure_secondMoment, ha2] at h
  rw [ENNReal.div_eq_inv_mul]
  simpa [mul_comm] using h

/- The Gaussian additive profile realizes the normalized value. -/
theorem exists_gaussianScaledLocationRisk_attaining_additive
    {κ : ℝ} (lam v : ℝ≥0) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hlam : 0 < lam) :
    ∃ A : ScalarSymmetricAtomlessAdditiveProfile κ,
      A.noiseSecondMoment = ENNReal.ofReal (scalarProfileMoment κ) ∧
      let a : ℝ := Real.sqrt (1 + (lam : ℝ))
      ∀ u : ℝ,
        ProfileKernel.scalarScaledLocationRisk
          (A.kernel.postprocess (fun z => z / a) (by fun_prop))
          (gaussianLocationProbabilityMeasure lam v : Measure ℝ) a u =
          (ENNReal.ofReal ((lam : ℝ) * (v : ℝ)) +
            ENNReal.ofReal (scalarProfileMoment κ)) /
            ENNReal.ofReal (1 + (lam : ℝ)) := by
  let P : ProbabilityMeasure ℝ := gaussianLocationProbabilityMeasure lam v
  have hP2 : probabilityMeasureRealSecondMoment P ≠ ∞ := by
    rw [show P = gaussianLocationProbabilityMeasure lam v by rfl,
      gaussianLocationProbabilityMeasure_secondMoment]
    exact ENNReal.coe_ne_top
  have hPmean : ∫ x : ℝ, x ∂(P : Measure ℝ) = 0 := by
    exact gaussianLocationProbabilityMeasure_mean lam v
  obtain ⟨A, hA, hRisk⟩ :=
    exists_scalarLocationRisk_attaining_additive P hκ hκ1 hP2 hPmean
  refine ⟨A, hA, ?_⟩
  dsimp
  intro u
  rw [← gaussianLocationProbabilityMeasure_coe lam v]
  have ha : Real.sqrt (1 + (lam : ℝ)) ≠ 0 := by
    exact ne_of_gt (Real.sqrt_pos.2 (by positivity))
  rw [ProfileKernel.scalarScaledLocationRisk_postprocess_div
    A.kernel (P : Measure ℝ) (Real.sqrt (1 + (lam : ℝ))) u ha]
  rw [hRisk]
  have ha2 : (Real.sqrt (1 + (lam : ℝ))) ^ 2 = 1 + (lam : ℝ) := by
    rw [Real.sq_sqrt]
    positivity
  have hP2' : probabilityMeasureRealSecondMoment P =
      ENNReal.ofReal ((lam : ℝ) * (v : ℝ)) := by
    rw [show P = gaussianLocationProbabilityMeasure lam v by rfl,
      gaussianLocationProbabilityMeasure_secondMoment]
    norm_num
  rw [hP2', ha2]
  rw [div_eq_mul_inv]
  ac_rfl

/- The same channel attains the full normalized infimum over all profile
kernels, while retaining its pointwise constant risk. -/
theorem exists_gaussianScaledLocationMinimaxRisk_attaining_additive
    {κ : ℝ} (lam v : ℝ≥0) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hlam : 0 < lam) :
    ∃ A : ScalarSymmetricAtomlessAdditiveProfile κ,
      A.noiseSecondMoment = ENNReal.ofReal (scalarProfileMoment κ) ∧
      (⨆ u : ℝ, ProfileKernel.scalarScaledLocationRisk
        (A.kernel.postprocess
          (fun z => z / Real.sqrt (1 + (lam : ℝ))) (by fun_prop))
        (gaussianLocationProbabilityMeasure lam v : Measure ℝ)
        (Real.sqrt (1 + (lam : ℝ))) u) =
        scalarScaledLocationMinimaxRisk κ
          (gaussianLocationProbabilityMeasure lam v)
          (Real.sqrt (1 + (lam : ℝ))) ∧
      (∀ u : ℝ, ProfileKernel.scalarScaledLocationRisk
        (A.kernel.postprocess
          (fun z => z / Real.sqrt (1 + (lam : ℝ))) (by fun_prop))
        (gaussianLocationProbabilityMeasure lam v : Measure ℝ)
        (Real.sqrt (1 + (lam : ℝ))) u =
        (ENNReal.ofReal ((lam : ℝ) * (v : ℝ)) +
          ENNReal.ofReal (scalarProfileMoment κ)) /
          ENNReal.ofReal (1 + (lam : ℝ))) := by
  obtain ⟨A, hA, hpoint⟩ :=
    exists_gaussianScaledLocationRisk_attaining_additive lam v hκ hκ1 hlam
  dsimp at hpoint
  refine ⟨A, hA, ?_, hpoint⟩
  have hsup :
      (⨆ u : ℝ, ProfileKernel.scalarScaledLocationRisk
        (A.kernel.postprocess
          (fun z => z / Real.sqrt (1 + (lam : ℝ))) (by fun_prop))
        (gaussianLocationProbabilityMeasure lam v : Measure ℝ)
        (Real.sqrt (1 + (lam : ℝ))) u) =
        (ENNReal.ofReal ((lam : ℝ) * (v : ℝ)) +
          ENNReal.ofReal (scalarProfileMoment κ)) /
          ENNReal.ofReal (1 + (lam : ℝ)) := by
    apply le_antisymm
    · exact iSup_le (fun u => (hpoint u).le)
    · rw [← hpoint 0]
      exact le_iSup _ 0
  rw [gaussianScaledLocationMinimaxRisk_eq lam v hκ hκ1 hlam]
  exact hsup

/-- The normalized Gaussian risk as the actual iterated integral in the manuscript. -/
theorem gaussianScaledLocationRisk_eq_integral {κ : ℝ}
    (K : ProfileKernel κ ℝ ℝ) (lam v : ℝ≥0) (u : ℝ) :
    K.scalarScaledLocationRisk (gaussianLocationProbabilityMeasure lam v : Measure ℝ)
      (Real.sqrt (1 + (lam : ℝ))) u =
      ∫⁻ g : ℝ, ∫⁻ z : ℝ, ENNReal.ofReal ((z - u) ^ 2)
        ∂K.kernel (Real.sqrt (1 + (lam : ℝ)) * u + Real.sqrt (lam : ℝ) * g)
        ∂gaussianReal 0 v := by
  rw [← gaussianLocationProbabilityMeasure_eq_sqrt_map]
  unfold ProfileKernel.scalarScaledLocationRisk
  apply lintegral_map _ (by fun_prop)
  exact (Measurable.lintegral_kernel (κ := K.kernel)
    (by fun_prop : Measurable (fun z : ℝ => ENNReal.ofReal ((z - u) ^ 2)))).comp
      (by fun_prop)

/-- Manuscript `lem:gaussian-profile-minimax`, `eq:gauss-profile-line-value`:
the infimum is over every scalar profile kernel, with the full real parameter space. -/
theorem gaussianProfileMinimaxRisk_eq {κ : ℝ}
    (lam v : ℝ≥0) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hlam : 0 < lam) :
    (⨅ K : ProfileKernel κ ℝ ℝ, ⨆ u : ℝ,
      ∫⁻ g : ℝ, ∫⁻ z : ℝ, ENNReal.ofReal ((z - u) ^ 2)
        ∂K.kernel (Real.sqrt (1 + (lam : ℝ)) * u + Real.sqrt (lam : ℝ) * g)
        ∂gaussianReal 0 v) =
      ENNReal.ofReal (((lam : ℝ) * (v : ℝ) + scalarProfileMoment κ) /
        (1 + (lam : ℝ))) := by
  simp_rw [← gaussianScaledLocationRisk_eq_integral]
  change scalarScaledLocationMinimaxRisk κ (gaussianLocationProbabilityMeasure lam v)
    (Real.sqrt (1 + (lam : ℝ))) = _
  rw [gaussianScaledLocationMinimaxRisk_eq lam v hκ hκ1 hlam,
    ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_add (by positivity) (scalarProfileMoment_nonneg hκ hκ1)]

/-- Manuscript `eq:gauss-profile-line-channel`: the actual scaled canonical
channel attains the sharp risk at every real parameter. -/
theorem gaussianProfileMinimaxRisk_attained {κ : ℝ}
    (lam v : ℝ≥0) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hlam : 0 < lam) :
    ∃ A : ScalarSymmetricAtomlessAdditiveProfile κ,
      A.noiseSecondMoment = ENNReal.ofReal (scalarProfileMoment κ) ∧
      ∀ u : ℝ,
        ∫⁻ g : ℝ, ∫⁻ z : ℝ, ENNReal.ofReal ((z - u) ^ 2)
          ∂(A.kernel.postprocess (fun z => z / Real.sqrt (1 + (lam : ℝ)))
            (by fun_prop)).kernel
              (Real.sqrt (1 + (lam : ℝ)) * u + Real.sqrt (lam : ℝ) * g)
          ∂gaussianReal 0 v =
        ENNReal.ofReal (((lam : ℝ) * (v : ℝ) + scalarProfileMoment κ) /
          (1 + (lam : ℝ))) := by
  obtain ⟨A, hA, hRisk⟩ := exists_gaussianScaledLocationRisk_attaining_additive
    lam v hκ hκ1 hlam
  refine ⟨A, hA, fun u => ?_⟩
  rw [← gaussianScaledLocationRisk_eq_integral, hRisk u,
    ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_add (by positivity) (scalarProfileMoment_nonneg hκ hκ1)]

end FormalDP
