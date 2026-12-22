import FormalDP.Statistics.VanTrees.Inequality

/-!
# Matrix van Trees for differentiable functional targets

The target may change dimension and need only be differentiable on the support
of the prior. Slicing the joint density along a parameter direction identifies
the mixed moment with the prior average of the target derivative. Applying
projection in each output direction gives the matrix bound of
`thm:matrix-functional-van-trees-foundation` in the federated van Trees paper.
The experiment can be any dominated transcript satisfying the stated density
and score regularity conditions.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace NNReal ENNReal
namespace FormalDP

variable {p q : ℕ} {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν]

/-- Integration by parts on each observation slice. The derivative of the
target may depend on the parameter. -/
private theorem functional_error_slice
    (w dw : E p → ℝ) (ψ : E p → E q) (c a : E q) (b : E p)
    (hψ : ∀ θ ∈ tsupport w, DifferentiableAt ℝ ψ θ)
    (hd : ∀ θ, HasLineDerivAt ℝ w (dw θ) θ b)
    (hD : Integrable (fun θ => ⟪a, fderiv ℝ ψ θ b⟫ * w θ))
    (he : Integrable (fun θ => ⟪c - ψ θ, a⟫ * w θ))
    (hm : Integrable (fun θ => ⟪c - ψ θ, a⟫ * dw θ)) :
    (∫ θ, ⟪c - ψ θ, a⟫ * dw θ) = ∫ θ, ⟪a, fderiv ℝ ψ θ b⟫ * w θ := by
  have he' (θ : E p) (hθ : θ ∈ tsupport w) :
      HasLineDerivAt ℝ (fun x => ⟪c - ψ x, a⟫) (-⟪a, fderiv ℝ ψ θ b⟫) θ b := by
    have hh := ((hψ θ hθ).hasFDerivAt.const_sub c).hasLineDerivAt b
    unfold HasLineDerivAt at *
    simpa only [inner_zero_right, zero_add, neg_apply,
      inner_neg_left, inner_neg_right, real_inner_comm a] using hh.inner ℝ (hasDerivAt_const (0 : ℝ) a)
  have hD' : Integrable (fun θ => -⟪a, fderiv ℝ ψ θ b⟫ * w θ) := by
    simp only [neg_mul]
    exact hD.neg
  have hi := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := (volume : Measure (E p))) (B := ContinuousLinearMap.mul ℝ ℝ)
    (f := fun θ => ⟪c - ψ θ, a⟫) (f' := fun θ => -⟪a, fderiv ℝ ψ θ b⟫)
    (g := w) (g' := dw) (v := b) hD' hm he he' (fun θ _ => hd θ)
  change (∫ θ, ⟪c - ψ θ, a⟫ * dw θ) = -(∫ θ, -⟪a, fderiv ℝ ψ θ b⟫ * w θ) at hi
  simpa only [neg_mul, integral_neg, neg_neg] using hi

/-- The expected derivative determines the mixed moment for each finite-error
direction. This uses the actual joint density, with no unbiasedness assumption. -/
theorem density_functional_error_score_moment
    (w : E p × Y → ℝ≥0) (hw : AEMeasurable w (volume.prod ν))
    {P : Measure (E p × Y)} [IsProbabilityMeasure P]
    (hP : (volume.prod ν).withDensity (fun z => (w z : ℝ≥0∞)) = P)
    (Z : E p × Y → E p) (hZ : MemLp Z 2 P)
    (ψ : E p → E q)
    (hψ : ∀ᵐ y ∂ν, ∀ θ ∈ tsupport (fun t => (w (t, y) : ℝ)), DifferentiableAt ℝ ψ θ)
    (hD : Integrable (fun z : E p × Y => fderiv ℝ ψ z.1) P)
    (T : Y → E q) (a : E q) (b : E p)
    (he : MemLp (fun z : E p × Y => ⟪T z.2 - ψ z.1, a⟫) 2 P)
    (hd : ∀ᵐ y ∂ν, ∀ θ, HasLineDerivAt ℝ (fun x => (w (x, y) : ℝ))
      ((w (θ, y) : ℝ) * ⟪Z (θ, y), b⟫) θ b) :
    (∫ z, ⟪T z.2 - ψ z.1, a⟫ * ⟪Z z, b⟫ ∂P) =
      ⟪a, (∫ z, fderiv ℝ ψ z.1 ∂P) b⟫ := by
  rw [← hP] at he hZ hD ⊢
  letI : IsProbabilityMeasure ((volume.prod ν).withDensity (fun z => (w z : ℝ≥0∞))) :=
    hP.symm ▸ inferInstance
  have hie : Integrable (fun z => ⟪T z.2 - ψ z.1, a⟫ * (w z : ℝ)) (volume.prod ν) := by
    simpa only [smul_eq_mul, mul_comm] using
      (integrable_withDensity_iff_integrable_coe_smul₀ hw).mp (he.integrable (by norm_num))
  have hip := integrable_product_of_memLp_two he (hZ.inner_const (𝕜 := ℝ) b)
  have hid : Integrable (fun z => ⟪T z.2 - ψ z.1, a⟫ * ((w z : ℝ) * ⟪Z z, b⟫))
      (volume.prod ν) := by
    convert! (integrable_withDensity_iff_integrable_coe_smul₀ hw).mp hip using 1
    funext z
    simp only [smul_eq_mul]
    ring
  have hDa := (hD.apply_continuousLinearMap b).const_inner (𝕜 := ℝ) a
  have hiD : Integrable (fun z => ⟪a, fderiv ℝ ψ z.1 b⟫ * (w z : ℝ)) (volume.prod ν) := by
    simpa only [smul_eq_mul, mul_comm] using
      (integrable_withDensity_iff_integrable_coe_smul₀ hw).mp hDa
  rw [ContinuousLinearMap.integral_apply hD, ← integral_inner (hD.apply_continuousLinearMap b)]
  calc
    _ = ∫ z, ⟪T z.2 - ψ z.1, a⟫ * ((w z : ℝ) * ⟪Z z, b⟫) ∂(volume.prod ν) := by
      rw [integral_withDensity_eq_integral_smul₀ hw]
      apply integral_congr_ae
      filter_upwards [] with z
      simp only [NNReal.smul_def, smul_eq_mul]
      ring
    _ = ∫ z, ⟪a, fderiv ℝ ψ z.1 b⟫ * (w z : ℝ) ∂(volume.prod ν) := by
      rw [integral_prod_symm _ hid, integral_prod_symm _ hiD]
      apply integral_congr_ae
      filter_upwards [hψ, hd, hie.prod_left_ae, hid.prod_left_ae, hiD.prod_left_ae]
        with y hψy hdy hey hmy hDy
      exact functional_error_slice (fun θ => (w (θ, y) : ℝ))
        (fun θ => (w (θ, y) : ℝ) * ⟪Z (θ, y), b⟫) ψ (T y) a b hψy hdy hDy hey hmy
    _ = _ := by
      rw [integral_withDensity_eq_integral_smul₀ hw]
      simp only [NNReal.smul_def, smul_eq_mul, mul_comm]

/-- The score projection for a rectangular mixed moment, including a singular
target derivative and zero-dimensional domain or codomain. -/
theorem functional_projection_lowerBound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {e : Ω → E q} (he : MemLp e 2 P) (Z : Score P p)
    (H : Matrix (Fin p) (Fin p) ℝ) (hH : H.PosDef)
    (hi : operatorMatrix p (fisherInformation Z) = H)
    (D : E p →L[ℝ] E q)
    (hc : ∀ a b, (∫ z, ⟪e z, a⟫ * ⟪Z.toFun z, b⟫ ∂P) = ⟪a, D b⟫) :
    (operatorMatrix q (secondMoment e he) -
      rectangularOperatorMatrix D * H⁻¹ * (rectangularOperatorMatrix D).transpose).PosSemidef := by
  have hp : PositiveDefinite (fisherInformation Z) :=
    (operatorMatrix_posDef_iff _).mp (hi.symm ▸ hH)
  let A := matrixInverseOperator (fisherInformation Z)
  have hA : operatorMatrix p A = H⁻¹ := by
    simp only [A, matrixInverseOperator, (operatorMatrix p).apply_symm_apply, hi]
  rw [← hA, ← operatorMatrix_rectangular_covariance, ← loewnerLE_iff_matrix]
  have ha : A.adjoint = A := (matrixInverseOperator_positiveDefinite hp).1
  refine ⟨?_, ?_⟩
  · simp only [map_sub, secondMoment_selfAdjoint, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint, ha, ContinuousLinearMap.comp_assoc]
  · intro a
    change 0 ≤ ⟪a, secondMoment e he a - D (A (D.adjoint a))⟫
    rw [inner_sub_right, secondMoment_quadratic, sub_nonneg, ← D.adjoint_inner_left]
    exact directional_projection_lowerBound (he.inner_const (𝕜 := ℝ) a) Z.memLp
      (fisherInformation Z) (D.adjoint a) (A (D.adjoint a))
      (fun b => (fisherInformation_quadratic Z b).symm)
      (fun b => by rw [hc, D.adjoint_inner_left]) (matrixInverseOperator_solve hp _)

section Experiment

variable (K : Kernel (E p) Y) [IsMarkovKernel K] (ρ : E p → ℝ≥0)
    [IsProbabilityMeasure (volume.withDensity (fun θ => (ρ θ : ℝ≥0∞)))]
    (hc : ContDiff ℝ 1 (fun θ => (ρ θ : ℝ)))
    (hI : Integrable (fun θ => ‖gradient (fun t => (ρ t : ℝ)) θ‖^2 / (ρ θ : ℝ)) volume)
    (s : ∀ θ, Score (K θ) p)
    (hm : AEStronglyMeasurable (fun z : E p × Y => (s z.1).toFun z.2)
      ((volume.withDensity (fun θ => (ρ θ : ℝ≥0∞))) ⊗ₘ K))
    (htrace : Integrable (fun θ => Matrix.trace (operatorMatrix p (fisherInformation (s θ))))
      (volume.withDensity (fun θ => (ρ θ : ℝ≥0∞))))
    (f : E p → Y → ℝ≥0) (hf : Measurable (fun z : E p × Y => f z.1 z.2))
    (hl : ∀ θ, ν.withDensity (fun y => (f θ y : ℝ≥0∞)) = K θ)
    (hd : ∀ b, ∀ᵐ y ∂ν, ∀ θ ∈ tsupport ρ, HasLineDerivAt ℝ (fun x => (f x y : ℝ))
      ((f θ y : ℝ) * ⟪(s θ).toFun y, b⟫) θ b)
    (ψ : E p → E q) (hψ : ∀ θ ∈ tsupport ρ, DifferentiableAt ℝ ψ θ)
    (hD : Integrable (fderiv ℝ ψ) (volume.withDensity (fun θ => (ρ θ : ℝ≥0∞))))
    (T : Y → E q)
local notation "πρ" => Measure.withDensity volume (fun θ => (ρ θ : ℝ≥0∞))
local notation "Jπ" => operatorMatrix p (fisherInformation (c1PriorScore ρ hc hI))
local notation "Dπ" => rectangularOperatorMatrix (∫ θ, fderiv ℝ ψ θ ∂πρ)

include hm htrace hf hl hd hψ hD

/-- The Bayes mixed moment before applying the information inequality.
This also lets a statistician project just the data score onto an observation. -/
theorem c1Prior_functional_mixedMoment
    (he : MemLp (fun z : E p × Y => T z.2 - ψ z.1) 2 (πρ ⊗ₘ K)) (a : E q) (b : E p) :
    (∫ z, ⟪T z.2 - ψ z.1, a⟫ * ⟪(c1PriorScore ρ hc hI).toFun z.1 +
      (s z.1).toFun z.2, b⟫ ∂(πρ ⊗ₘ K)) = ⟪a, (∫ θ, fderiv ℝ ψ θ ∂πρ) b⟫ := by
  have hs := experimentScore_memLp_of_integrable_trace K s hm htrace
  let Z := bayesScore K (c1PriorScore ρ hc hI) _ hs
    (Filter.Eventually.of_forall fun θ => (s θ).centered)
  have hρ : Measurable ρ := measurable_coe_nnreal_real_iff.mp hc.continuous.measurable
  have hDj : Integrable (fun z : E p × Y => fderiv ℝ ψ z.1) (πρ ⊗ₘ K) :=
    (MeasurePreserving.integrable_comp
      (show MeasurePreserving Prod.fst (πρ ⊗ₘ K) πρ from
        ⟨measurable_fst, Measure.fst_compProd _ K⟩) hD.aestronglyMeasurable).mpr hD
  have hmean : (∫ z, fderiv ℝ ψ z.1 ∂(πρ ⊗ₘ K)) = ∫ θ, fderiv ℝ ψ θ ∂πρ := by
    rw [Measure.integral_compProd hDj]
    simp
  rw [← hmean]
  refine density_functional_error_score_moment (fun z => ρ z.1 * f z.1 z.2)
    ((hρ.comp measurable_fst).mul hf).aemeasurable (bayes_product_density_law K ρ hρ f hf hl)
    _ Z.memLp ψ ?_ hDj T a b (he.inner_const (𝕜 := ℝ) a) ?_
  · filter_upwards [] with y
    intro θ hθ
    apply hψ θ
    refine closure_mono ?_ hθ
    intro t ht
    change ρ t ≠ 0
    intro hz
    exact ht (by simp [hz])
  · filter_upwards [hd b] with y hy
    intro θ
    exact bayes_product_density_hasLineDeriv_of_support ρ (fun x => f x y)
      (priorLogScore ρ) (fun x => (s x).toFun y) θ b
      (prior_gradient_lineDeriv ρ _ (priorLogScore_hasGradient ρ hc) θ b) (hy θ)

/-- `thm:matrix-functional-van-trees-foundation`, matrix form. The estimator
may be biased. Finite error in L² is needed to form its real moment matrix.
The derivative of the conditional density is used only on the prior support. -/
theorem c1Prior_vanTrees_functional_matrix
    (hJ : (Jπ).PosDef)
    (he : MemLp (fun z : E p × Y => T z.2 - ψ z.1) 2 (πρ ⊗ₘ K)) :
    (operatorMatrix q (secondMoment (fun z : E p × Y => T z.2 - ψ z.1) he) -
      Dπ * (Jπ + averageFisherMatrix K πρ s)⁻¹ * (Dπ).transpose).PosSemidef := by
  have hs := experimentScore_memLp_of_integrable_trace K s hm htrace
  let Z := bayesScore K (c1PriorScore ρ hc hI) _ hs
    (Filter.Eventually.of_forall fun θ => (s θ).centered)
  refine functional_projection_lowerBound he Z _
    (hJ.add_posSemidef (averageFisherMatrix_posSemidef K s hs)) ?_
    (∫ θ, fderiv ℝ ψ θ ∂πρ) ?_
  · ext i j
    exact bayesScore_fisher_matrix K (c1PriorScore ρ hc hI) s hs i j
  exact c1Prior_functional_mixedMoment K ρ hc hI s hm htrace f hf hl hd ψ hψ hD T he

/-- Trace form of `thm:matrix-functional-van-trees-foundation` for all
measurable estimators. Infinite risk satisfies the inequality automatically. -/
theorem c1Prior_vanTrees_functional_trace
    (hJ : (Jπ).PosDef) (hψm : Measurable ψ) (hT : Measurable T) :
    ENNReal.ofReal (Matrix.trace
      (Dπ * (Jπ + averageFisherMatrix K πρ s)⁻¹ * (Dπ).transpose)) ≤
      ∫⁻ θ, ∫⁻ y, ENNReal.ofReal (‖T y - ψ θ‖^2) ∂K θ ∂πρ := by
  let e : E p × Y → E q := fun z => T z.2 - ψ z.1
  have he : Measurable e := (hT.comp measurable_snd).sub (hψm.comp measurable_fst)
  have hloss : Measurable (fun z => ENNReal.ofReal (‖e z‖^2)) :=
    (he.norm.pow_const _).ennreal_ofReal
  rw [← Measure.lintegral_compProd hloss]
  by_cases hi : MemLp e 2 (πρ ⊗ₘ K)
  · have hb := (c1Prior_vanTrees_functional_matrix K ρ hc hI s hm htrace f hf hl hd
      ψ hψ hD T hJ hi).trace_nonneg
    rw [Matrix.trace_sub, sub_nonneg, secondMoment_trace] at hb
    rw [← ofReal_integral_eq_lintegral_ofReal hi.norm.integrable_sq
      (Filter.Eventually.of_forall fun z => sq_nonneg ‖e z‖)]
    exact ENNReal.ofReal_le_ofReal hb
  · have hinf : (∫⁻ z, ENNReal.ofReal (‖e z‖^2) ∂(πρ ⊗ₘ K)) = ∞ := by
      by_contra hh
      apply hi
      exact (memLp_two_iff_integrable_sq_norm he.aestronglyMeasurable).mpr
        ((lintegral_ofReal_ne_top_iff_integrable (he.aestronglyMeasurable.norm.pow 2)
          (Filter.Eventually.of_forall fun z => sq_nonneg ‖e z‖)).mp hh)
    rw [hinf]
    exact le_top

end Experiment
end FormalDP
end
