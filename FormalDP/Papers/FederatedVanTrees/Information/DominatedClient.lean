import FormalDP.Probability.PosteriorExpectation
import FormalDP.Statistics.Scores.Pullback
import FormalDP.Papers.FederatedVanTrees.Information.MatrixClient
import FormalDP.Statistics.DensityModels.DominatedFamily

/-!
# Single-client information inequalities for original log gradients

The iid equality in A.1 uses the score of the released statistic.
The heterogeneous bound in A.2 requires only the raw log gradients
and the actual joint law of the independent inputs and the release.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix
namespace FormalDP
variable {p n : ℕ} {Θ : Set (E p)} {θ : E p}
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ρ : ℝ}

/-- Lemma A.1 for any version of the output score satisfying the first
projection identity of Assumption 1(vii). -/
theorem singleClient_dominated_trace
    (F : DominatedFamily Θ X) (hr : F.RegularAt θ)
    (M : Mechanism X Y n) (hρ : 0 ≤ ρ) (hM : IsZCDP M ρ)
    (t : Y → E p) (ht : AEMeasurable t ((iidLaw (F.law θ) n).bind M.kernel))
    (he : let R := iidLaw (F.law θ) n ⊗ₘ M.kernel
          t ∘ Prod.snd =ᵐ[R] R[fun z => ∑ i, F.logGradient θ (z.1 i) |
            MeasurableSpace.comap Prod.snd ‹MeasurableSpace Y›]) :
    let R := iidLaw (F.law θ) n ⊗ₘ M.kernel
    let m := MeasurableSpace.comap (Prod.snd : Dataset X n × Y → Y) inferInstance
    let I := scoreInformation ((iidLaw (F.law θ) n).bind M.kernel) t
    (∫ z, ‖(R[fun w => ∑ i, F.logGradient θ (w.1 i) | m]) z‖ ^ 2 ∂R) =
      Matrix.trace (operatorMatrix p I) ∧
    Matrix.trace (operatorMatrix p I) ≤
      min ((Real.exp (2 * ρ) - 1) * (n : ℝ)^2 * ‖F.information θ‖)
        ((n : ℝ) * Matrix.trace (operatorMatrix p (F.information θ))) := by
  letI : IsProbabilityMeasure (F.law θ) := F.probability θ hr.mem
  let s := F.pointScore hr
  have hh := kernelScore_eq_of_ae_projection (iidScore s n) M.kernel ht he
  intro R m I
  have hi : fisherInformation (kernelScore (iidScore s n) M.kernel) = I :=
    fisher_eq_scoreInformation _ hh.symm
  rw [← hi, ← F.pointScore_fisher hr]
  exact ⟨singleClient_conditional_energy M s, singleClient_zcdp_information_min M s hρ hM⟩

/-- Lemma A.1 with the actual log gradient of a prescribed output
density. The joint projection identity gives marginal measurability
even when the parameter is on the boundary of the domain. -/
theorem singleClient_likelihood_trace [StandardBorelSpace X]
    (F : DominatedFamily Θ X) (hr : F.RegularAt θ)
    (M : Mechanism X Y n) (hρ : 0 ≤ ρ) (hM : IsZCDP M ρ)
    (ν : Measure Y) (q : E p → Y → ℝ≥0)
    (hl : ∀ u ∈ Θ, ν.withDensity (fun y => (q u y : ℝ≥0∞)) =
      (iidLaw (F.law u) n).bind M.kernel)
    (he : let R := iidLaw (F.law θ) n ⊗ₘ M.kernel
          (fun y => gradient (fun u => Real.log (q u y : ℝ)) θ) ∘ Prod.snd =ᵐ[R]
            R[fun z => ∑ i, F.logGradient θ (z.1 i) |
              MeasurableSpace.comap Prod.snd ‹MeasurableSpace Y›]) :
    let R := iidLaw (F.law θ) n ⊗ₘ M.kernel
    let m := MeasurableSpace.comap (Prod.snd : Dataset X n × Y → Y) inferInstance
    let μ := ν.withDensity (fun y => (q θ y : ℝ≥0∞))
    let t := fun y => gradient (fun u => Real.log (q u y : ℝ)) θ
    let I := operatorMatrix p (scoreInformation μ t)
    MemLp t 2 μ ∧ (∫ y, t y ∂μ) = 0 ∧
    (∫ z, ‖(R[fun w => ∑ i, F.logGradient θ (w.1 i) | m]) z‖ ^ 2 ∂R) = I.trace ∧
    I.trace ≤ min ((Real.exp (2 * ρ) - 1) * (n : ℝ)^2 * ‖F.information θ‖)
      ((n : ℝ) * Matrix.trace (operatorMatrix p (F.information θ))) := by
  letI : IsProbabilityMeasure (F.law θ) := F.probability θ hr.mem
  letI : Nonempty (Dataset X n) := nonempty_of_isProbabilityMeasure (iidLaw (F.law θ) n)
  intro R m μ t I
  have ht : AEMeasurable t ((iidLaw (F.law θ) n).bind M.kernel) :=
    (integrable_of_condExp_eq _ M.kernel he).aestronglyMeasurable.aemeasurable
  let s := iidScore (F.pointScore hr) n
  have hu := kernelScore_eq_of_ae_projection s M.kernel ht he
  unfold I μ
  rw [hl θ hr.mem]
  exact ⟨(kernelScore s M.kernel).memLp.ae_eq hu.symm,
    (integral_congr_ae hu).trans (kernelScore s M.kernel).centered,
    singleClient_dominated_trace F hr M hρ hM t ht he⟩

/-- Lemma A.2 with J given by the sum of the actual record information
matrices. All record spaces and all reference measures may differ. -/
theorem singleClient_dominated_matrix
    {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → Type*} [∀ i, MeasurableSpace (D i)]
    (F : (i : ι) → DominatedFamily Θ (D i)) (hr : ∀ i, (F i).RegularAt θ)
    (K : Kernel ((i : ι) → D i) Y) [IsMarkovKernel K] (hρ : 0 ≤ ρ) (hK : IsProductZCDP K ρ) :
    let ν := fun i => (F i).law θ
    let S := fun x : (i : ι) → D i => ∑ i, (F i).logGradient θ (x i)
    let R := Measure.pi ν ⊗ₘ K
    let J := ∑ i, operatorMatrix p ((F i).information θ)
    let U := R[S ∘ Prod.fst | MeasurableSpace.comap Prod.snd ‹MeasurableSpace Y›]
    let A := operatorMatrix p (scoreInformation R U)
    operatorMatrix p (scoreInformation (Measure.pi ν) S) = J ∧
      ∃ hJ : J.PosSemidef, A.PosSemidef ∧ (J - A).PosSemidef ∧
        Matrix.trace (rangeInverse hJ.isHermitian * A) ≤
          (Real.exp (2 * ρ) - 1) * (Fintype.card ι : ℝ) := by
  intro ν S R J U A
  letI (i : ι) : IsProbabilityMeasure (ν i) := (F i).probability θ (hr i).mem
  let s := fun i => (F i).pointScore (hr i)
  let r := independentScore ν s
  have hj : operatorMatrix p (fisherInformation r) = J := by
    rw [show r = independentScore ν s from rfl, independentScore_fisher, map_sum]
    exact Finset.sum_congr rfl fun i _ => congrArg (operatorMatrix p) ((F i).pointScore_fisher (hr i))
  have hs : fisherInformation r = scoreInformation (Measure.pi ν) S :=
    fisher_eq_scoreInformation _ Filter.EventuallyEq.rfl
  have ha : operatorMatrix p (fisherInformation (kernelScore r K)) = A :=
    congrArg (operatorMatrix p) (kernelScore_information r K)
  rw [← hs, ← hj, ← ha]
  exact ⟨rfl, (operatorMatrix_posSemidef_iff _).mpr (fisherInformation_positiveSemidefinite r),
    singleClient_matrix_zcdp_information ν s K hρ hK⟩

/-- A.2 for all parameter restrictions at once. The sample, released
statistic and privacy budget stay fixed throughout the comparison. -/
theorem singleClient_affine_trace
    {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → Type*} [∀ i, MeasurableSpace (D i)]
    (F : (i : ι) → DominatedFamily Θ (D i)) (hr : ∀ i, (F i).RegularAt θ)
    (K : Kernel ((i : ι) → D i) Y) [IsMarkovKernel K] (hρ : 0 ≤ ρ) (hK : IsProductZCDP K ρ) :
    let ν := fun i => (F i).law θ
    letI : ∀ i, IsProbabilityMeasure (ν i) := fun i => (F i).probability θ (hr i).mem
    let u := fun i => (F i).pointScore (hr i)
    let S := independentScore ν u
    S.channelTrace K ≤ (Real.exp (2 * ρ) - 1) * (Fintype.card ι : ℝ) ∧
    (∀ (r : ℕ) (L : E r →L[ℝ] E p),
      (independentScore ν (fun i => (u i).pullback L)).channelTrace K ≤ S.channelTrace K) ∧
    (∀ (r : ℕ) (T : E r ≃L[ℝ] E p),
      (independentScore ν (fun i => (u i).pullback T.toContinuousLinearMap)).channelTrace K =
        S.channelTrace K) := by
  intro ν u S
  letI (i : ι) : IsProbabilityMeasure (ν i) := (F i).probability θ (hr i).mem
  refine ⟨(singleClient_matrix_zcdp_information ν u K hρ hK).2.2,?_,?_⟩
  · intro r L
    rw [← Score.pullback_independent L ν u]
    exact S.pullback_trace_le L K
  · intro r T
    rw [← Score.pullback_independent T.toContinuousLinearMap ν u]
    exact S.pullback_trace_equiv K T

end FormalDP
end
