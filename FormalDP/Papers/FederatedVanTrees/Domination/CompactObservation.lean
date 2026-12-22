import FormalDP.Papers.FederatedVanTrees.Domination.CompactSample

/-!
# Functional van Trees bounds in terms of the original observation

The information is defined on the joint raw data and observation space.
It is the second moment of the conditional expectation of the sum of raw
log gradients. The observation can be any parameter-independent Markov
channel, including the complete public history. No privacy is needed.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
open Filter
namespace CompactSample
variable {p d : ℕ} {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {n : ι → ℕ} {ρ : ι → ℝ} {Θ : Set (E p)}
    (F : CompactSample Θ X n) (π : CompactPrior Θ)
variable [Fintype ι]

/-- The sum of the actual record log gradients. -/
def fullGradient (θ : E p) (x : (i : ι) → Dataset (X i) (n i)) : E p := ∑ i, F.siteGradient θ i (x i)

theorem input_gradient (h : (interior Θ).Nonempty) {θ : E p} (hθ : θ ∈ interior Θ) :
    ((F.scores h).inputScore θ).toFun =ᵐ[Measure.pi (F.law θ)] F.fullGradient θ := by
  letI (i : ι) : IsProbabilityMeasure (F.law θ i) := by
    rw [← F.scores_law h hθ]
    infer_instance
  have he (i) : ∀ᵐ x ∂Measure.pi (F.law θ),
      ((F.scores h).siteScore θ i).toFun (x i) = F.siteGradient θ i (x i) :=
    (Measure.quasiMeasurePreserving_eval (F.law θ) i).ae (F.scores_gradient h hθ i)
  filter_upwards [ae_all_iff.mpr he] with x hx
  change (∑ i, ((F.scores h).siteScore θ i).toFun (x i)) = ∑ i, F.siteGradient θ i (x i)
  exact Finset.sum_congr rfl fun i _ => hx i

variable {W : Type*} [MeasurableSpace W]
    (K : Kernel ((i : ι) → Dataset (X i) (n i)) W) [IsMarkovKernel K]

/-- The moment of the projected score in the transcript projection
identity of Assumption 1(vii). -/
def observedInformation (θ : E p) :=
  let P := Measure.pi (F.law θ) ⊗ₘ K
  operatorMatrix p (scoreInformation P
    (P[(F.fullGradient θ) ∘ Prod.fst | MeasurableSpace.comap Prod.snd ‹MeasurableSpace W›]))

theorem observed_eq (h : (interior Θ).Nonempty) {θ : E p} (hθ : θ ∈ interior Θ) :
    operatorMatrix p (fisherInformation (kernelScore ((F.scores h).inputScore θ) K)) =
      F.observedInformation K θ := by
  let R := F.scores h
  let s := R.inputScore θ
  have he : R.input θ = Measure.pi (F.law θ) := congrArg Measure.pi (F.scores_law h hθ)
  have hc : fisherInformation (kernelScore s K) =
      fisherInformation (conditionalScore (jointScore s K) measurable_snd.comap_le) :=
    selfAdjoint_eq_of_quadratic_eq (fisherInformation_selfAdjoint _)
      (fisherInformation_selfAdjoint _) (kernelScore_fisher_quadratic s K)
  unfold observedInformation
  rw [← he, hc]
  apply congrArg (operatorMatrix p)
  apply fisher_eq_scoreInformation
  have ha := F.input_gradient h hθ
  rw [← he] at ha
  have hp : MeasurePreserving Prod.fst (R.input θ ⊗ₘ K) (R.input θ) :=
    ⟨measurable_fst, Measure.fst_compProd _ _⟩
  exact condExp_congr_ae (hp.quasiMeasurePreserving.ae ha)

/-- The prior average is well defined independently of the extension
and of any versions used to construct projected scores. -/
def observedAverage := Matrix.of fun i j => ∫ θ, F.observedInformation K θ i j ∂π.law

theorem observed_average_eq :
    let R := F.scores π.nonempty
    averageFisherMatrix (K ∘ₖ R.input) π.law (fun θ => kernelScore (R.inputScore θ) K) =
      F.observedAverage π K := by
  intro R
  ext i j
  apply integral_congr_ae
  filter_upwards [π.ae_interior] with θ hθ
  exact congrArg (fun M => M i j) (F.observed_eq K π.nonempty hθ)

variable [MeasurableSpace.CountableOrCountablyGenerated (E p) W]
    (hi : ∀ i, Integrable (fun θ => ‖F.siteInformation θ i‖) π.law)
    (ψ : E p → E d) (hψ : ContDiffOn ℝ 1 ψ Θ) (f : W → E d) (hf : Measurable f)
include hi

/-- No moment or measurability assumptions on a separately supplied
transcript score are needed. -/
theorem observed_integrable : Integrable (F.observedInformation K) π.law := by
  let S := F.scores π.nonempty
  obtain ⟨t,hm,he,ht,_⟩ := HasTestScoreAt.projected_information S.input S.inputScore
    K S.measurable_inputScore π.law (S.input_integrable π.density (F.scores_integrable π hi))
  have hs := experimentScore_memLp_of_integrable_trace (K ∘ₖ S.input) t
    hm.aestronglyMeasurable ht
  refine Integrable.of_eval fun i => Integrable.of_eval fun j => ?_
  have h := integrable_product_of_memLp_two
    (hs.inner_const (𝕜 := ℝ) (EuclideanSpace.basisFun (Fin p) ℝ i))
    (hs.inner_const (𝕜 := ℝ) (EuclideanSpace.basisFun (Fin p) ℝ j))
  refine h.integral_compProd.congr ?_
  filter_upwards [π.ae_interior] with θ hθ
  have hh : operatorMatrix p (fisherInformation (t θ)) = F.observedInformation K θ :=
    (congrArg (operatorMatrix p) (fisherInformation_congr_ae (t θ) _ (he θ))).trans
      (F.observed_eq K π.nonempty hθ)
  rw [← hh, operatorMatrix_apply, ← secondMoment_score, secondMoment_bilinear]
  rfl

theorem observedAverage_eq_integral :
    F.observedAverage π K = ∫ θ, F.observedInformation K θ ∂π.law := by
  have hh := F.observed_integrable π K hi
  ext i j
  exact ((congrArg (fun f => f j) (eval_integral (fun i => hh.eval i) i)).trans
    (eval_integral (fun j => (hh.eval i).eval j) j)).symm

theorem observed_total_posDef : (π.information + F.observedAverage π K).PosDef := by
  rw [F.observedAverage_eq_integral π K hi]
  apply π.posDef.add_posSemidef
  refine matrix_integral_posSemidef _ (F.observed_integrable π K hi) ?_
  filter_upwards [π.ae_interior] with θ hθ
  rw [← F.observed_eq K π.nonempty hθ]
  exact (operatorMatrix_posSemidef_iff _).mpr (fisherInformation_positiveSemidefinite _)

include hψ hf

/-- B.1 in all finite-dimensional contrasts, allowing infinite Bayes
risk. The target needs to be defined and C¹ only on the parameter set. -/
theorem observed_contrast {r : ℕ} (R : E d →L[ℝ] E r) :
    let D := rectangularOperatorMatrix (∫ θ, fderiv ℝ ψ θ ∂π.law)
    let L := rectangularOperatorMatrix R
    ENNReal.ofReal (Matrix.trace
      (L * (D * (π.information + F.observedAverage π K)⁻¹ * Dᵀ) * Lᵀ)) ≤
      ∫⁻ θ, ∫⁻ y, ENNReal.ofReal (‖R (f y - ψ θ)‖^2) ∂(Measure.pi (F.law θ)).bind K ∂π.law := by
  let S := F.scores π.nonempty
  obtain ⟨φ,hm,hφ,hD,he,hd⟩ :=
    compact_prior_target π.density π.smooth π.support π.compact hψ
  have hd' : fderiv ℝ φ =ᵐ[π.law] fderiv ℝ ψ := hd
  have hh := BayesScoreIdentity.channel_contrast S.input π.density π.smooth π.energy
    S.inputScore (F.input_identity π hi) K S.measurable_inputScore
    (S.input_integrable π.density (F.scores_integrable π hi)) φ hφ hD hm π.hasCompactSupport f hf R
  dsimp only at hh ⊢
  rw [← π.fisher, ← F.observed_average_eq π K, ← integral_congr_ae hd']
  refine hh.trans (le_of_eq (lintegral_congr_ae ?_))
  filter_upwards [π.ae_interior, he] with θ hθ hθ'
  rw [hθ', show (K ∘ₖ S.input) θ = (Measure.pi (F.law θ)).bind K by
    change (Measure.pi (S.law θ)).bind K = _
    rw [show S.law θ = F.law θ from F.scores_law _ hθ]]

/-- B.1 in literal entrywise expectation form. A finite squared risk
ensures the matrix on the left of the Loewner comparison is defined. -/
theorem observed_matrix
    (hrisk : (∫⁻ θ, ∫⁻ y, ENNReal.ofReal (‖f y - ψ θ‖^2)
      ∂(Measure.pi (F.law θ)).bind K ∂π.law) ≠ ∞) :
    let D := rectangularOperatorMatrix (∫ θ, fderiv ℝ ψ θ ∂π.law)
    let V := Matrix.of fun i j => ∫ θ, ∫ y,
      (f y - ψ θ) i * (f y - ψ θ) j ∂(Measure.pi (F.law θ)).bind K ∂π.law
    (V - D * (π.information + F.observedAverage π K)⁻¹ * Dᵀ).PosSemidef := by
  intro D V
  let S := F.scores π.nonempty
  let L := K ∘ₖ S.input
  have hL (θ) (hθ : θ ∈ interior Θ) : L θ = (Measure.pi (F.law θ)).bind K := by
    change (Measure.pi (S.law θ)).bind K = _
    rw [show S.law θ = F.law θ from F.scores_law _ hθ]
  obtain ⟨φ,hm,hφ,hD,he,hd⟩ :=
    compact_prior_target π.density π.smooth π.support π.compact hψ
  have hd' : fderiv ℝ φ =ᵐ[π.law] fderiv ℝ ψ := hd
  let e (z : E p × W) := f z.2 - φ z.1
  have hem : Measurable e := (hf.comp measurable_snd).sub (hm.comp measurable_fst)
  have he2 : MemLp e 2 (π.law ⊗ₘ L) := by
    apply (memLp_two_iff_integrable_sq_norm hem.aestronglyMeasurable).mpr
    apply (lintegral_ofReal_ne_top_iff_integrable (hem.aestronglyMeasurable.norm.pow 2)
      (Eventually.of_forall fun z => sq_nonneg ‖e z‖)).mp
    simp only [Pi.pow_apply]
    rw [Measure.lintegral_compProd (μ := π.law) (κ := L) (hem.norm.pow_const 2).ennreal_ofReal]
    refine Ne.symm (Ne.trans_eq hrisk.symm (lintegral_congr_ae ?_))
    filter_upwards [π.ae_interior, he] with θ hθ hθ'
    simp only [e, hL θ hθ, hθ']
  have hv : V = operatorMatrix d (secondMoment e he2) := by
    have hc (i : Fin d) : MemLp (fun z => e z i) 2 (π.law ⊗ₘ L) := by
      simpa only [EuclideanSpace.inner_basisFun_real] using
        he2.inner_const (𝕜 := ℝ) (EuclideanSpace.basisFun (Fin d) ℝ i)
    ext i j
    rw [secondMoment_matrix_apply, Measure.integral_compProd
      (integrable_product_of_memLp_two (hc i) (hc j))]
    apply integral_congr_ae
    filter_upwards [π.ae_interior, he] with θ hθ hθ'
    simp only [e, hL θ hθ, hθ']
  unfold D
  rw [hv, ← π.fisher, ← F.observed_average_eq π K, ← integral_congr_ae hd']
  exact BayesScoreIdentity.channel_matrix S.input π.density π.smooth π.energy
    S.inputScore (F.input_identity π hi) K S.measurable_inputScore
    (S.input_integrable π.density (F.scores_integrable π hi)) φ hφ hD hm π.hasCompactSupport f hf he2

/-- The trace inequality for the original target without a finiteness
condition on the decision. -/
theorem observed_trace :
    let D := rectangularOperatorMatrix (∫ θ, fderiv ℝ ψ θ ∂π.law)
    ENNReal.ofReal (Matrix.trace (D * (π.information + F.observedAverage π K)⁻¹ * Dᵀ)) ≤
      ∫⁻ θ, ∫⁻ y, ENNReal.ofReal (‖f y - ψ θ‖^2) ∂(Measure.pi (F.law θ)).bind K ∂π.law := by
  let I := ContinuousLinearMap.id ℝ (E d)
  have he : rectangularOperatorMatrix I = 1 := LinearMap.toMatrix_id _
  have hid (z : E d) : I z = z := rfl
  simpa only [he, hid, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one] using
    F.observed_contrast π K hi ψ hψ f hf I

omit hψ hf in
/-- The identity-target consequence of B.1. -/
theorem observed_identity (g : W → E p) (hg : Measurable g) :
    ENNReal.ofReal (Matrix.trace (π.information + F.observedAverage π K)⁻¹) ≤
      ∫⁻ θ, ∫⁻ y, ENNReal.ofReal (‖g y - θ‖^2) ∂(Measure.pi (F.law θ)).bind K ∂π.law := by
  let I := ContinuousLinearMap.id ℝ (E p)
  have he : rectangularOperatorMatrix I = 1 := LinearMap.toMatrix_id _
  have hid (z : E p) : I z = z := rfl
  have hd : fderiv ℝ I = fun _ => I := funext fun _ => I.hasFDerivAt.fderiv
  simpa only [hd, integral_const, probReal_univ, one_smul, he, hid, Matrix.one_mul,
    Matrix.transpose_one, Matrix.mul_one] using
    F.observed_trace π K hi I I.contDiff.contDiffOn g hg

end CompactSample
end FormalDP
end
