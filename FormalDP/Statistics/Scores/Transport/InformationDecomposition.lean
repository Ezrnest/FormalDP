import FormalDP.Statistics.Scores.Moments.SecondMoment
import FormalDP.Statistics.DQM.Markov

/-!
# Statistics / Scores / Transport / InformationDecomposition

The residual score accounts for the Fisher information lost through a Markov channel.
-/

section

/-! Exact information lost through a Markov channel, under the actual joint law.
This supplies the total-covariance step of `lem:trans-count-residual-info`. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace FormalDP
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {P : Measure X} [IsProbabilityMeasure P] {p : ℕ}

/-- The observed score minus the original score, on the actual input/output joint space. -/
def kernelScoreResidual (s : Score P p) (K : Kernel X Y) [IsMarkovKernel K] (z : X × Y) : E p :=
  (kernelScore s K).toFun z.2 - s.toFun z.1

/-- The actual score residual is square-integrable; no moment condition is added. -/
theorem kernelScoreResidual_memLp (s : Score P p) (K : Kernel X Y) [IsMarkovKernel K] :
    MemLp (kernelScoreResidual s K) 2 (P ⊗ₘ K) :=
  ((kernelScore s K).memLp.comp_measurePreserving
    ⟨measurable_snd, Measure.snd_compProd P K⟩).sub (jointScore s K).memLp

/-- Exact Fisher decomposition for any actual Markov channel and centered L² input score. -/
theorem kernelScore_fisher_decomposition (s : Score P p) (K : Kernel X Y) [IsMarkovKernel K] :
    fisherInformation s = fisherInformation (kernelScore s K) +
      secondMoment (kernelScoreResidual s K) (kernelScoreResidual_memLp s K) := by
  have hj : fisherInformation (jointScore s K) = fisherInformation s :=
    selfAdjoint_eq_of_quadratic_eq (fisherInformation_selfAdjoint _)
      (fisherInformation_selfAdjoint _) (jointScore_fisher_quadratic s K)
  have ho : fisherInformation (conditionalScore (jointScore s K) measurable_snd.comap_le) =
      fisherInformation (kernelScore s K) :=
    (selfAdjoint_eq_of_quadratic_eq (fisherInformation_selfAdjoint _)
      (fisherInformation_selfAdjoint _) (kernelScore_fisher_quadratic s K)).symm
  have hd := conditionalScore_fisher_decomposition (jointScore s K) measurable_snd.comap_le
  rw [hj, ho] at hd
  rw [hd]
  congr 1
  apply secondMoment_congr_ae
  exact Filter.Eventually.of_forall fun z => by
    change (conditionalScore (jointScore s K) measurable_snd.comap_le).toFun z -
      s.toFun z.1 = (kernelScore s K).toFun z.2 - s.toFun z.1
    rw [← kernelScore_comp_snd]
    rfl

/-- The residual matrix is the exact difference between input and output information. -/
theorem kernelScore_residual_information (s : Score P p) (K : Kernel X Y) [IsMarkovKernel K] :
    secondMoment (kernelScoreResidual s K) (kernelScoreResidual_memLp s K) =
      fisherInformation s - fisherInformation (kernelScore s K) := by
  have h := kernelScore_fisher_decomposition s K
  rw [h]
  abel

/-- The exact decomposition also holds for any actual output-score version identified
by its law and conditional expectation; its residual is computed from that version. -/
theorem fisherInformation_decomposition_of_conditionalScore {ν : Measure Y}
    (s : Score P p) (K : Kernel X Y) [IsMarkovKernel K] (t : Score ν p)
    (hl : ν = K ∘ₘ P)
    (hc : (fun z : X × Y => t.toFun z.2) =ᵐ[P ⊗ₘ K]
      (conditionalScore (jointScore s K) measurable_snd.comap_le).toFun) :
    ∃ hr : MemLp (fun z : X × Y => t.toFun z.2 - s.toFun z.1) 2 (P ⊗ₘ K),
      fisherInformation s = fisherInformation t +
        secondMoment (fun z : X × Y => t.toFun z.2 - s.toFun z.1) hr := by
  have he : kernelScoreResidual s K =ᵐ[P ⊗ₘ K]
      (fun z : X × Y => t.toFun z.2 - s.toFun z.1) := by
    filter_upwards [hc] with z hz
    dsimp only [kernelScoreResidual]
    rw [hz, ← kernelScore_comp_snd]
    rfl
  refine ⟨(kernelScoreResidual_memLp s K).ae_eq he, ?_⟩
  rw [fisherInformation_eq_kernelScore s K t hl hc, kernelScore_fisher_decomposition s K]
  congr 1
  exact secondMoment_congr_ae _ _ he

/-- For a linearly represented input score, lost information is the congruence of
the actual conditional residual of the underlying random vector. -/
theorem kernelScore_fisher_linearResidual (s : Score P p) (K : Kernel X Y)
    [IsMarkovKernel K] (f : X → E p) (hf : MemLp f 2 P) (B : E p →L[ℝ] E p)
    (hs : s.toFun =ᵐ[P] (fun x => B (f x))) :
    let F := fun z : X × Y => f z.1
    let hF : MemLp F 2 (P ⊗ₘ K) := hf.comp_measurePreserving
      ⟨measurable_fst, Measure.fst_compProd P K⟩
    fisherInformation (kernelScore s K) =
      B.comp ((secondMoment f hf).comp B.adjoint) -
      B.comp ((secondMoment
        (fun z => (P ⊗ₘ K)[F | (inferInstance : MeasurableSpace Y).comap Prod.snd] z - F z)
        ((hF.condExp (by norm_num)).sub hF)).comp B.adjoint) := by
  let F := fun z : X × Y => f z.1
  have hpres : MeasurePreserving (Prod.fst : X × Y → X) (P ⊗ₘ K) P :=
    ⟨measurable_fst, Measure.fst_compProd P K⟩
  have hF : MemLp F 2 (P ⊗ₘ K) := hf.comp_measurePreserving hpres
  have hsJ : (jointScore s K).toFun =ᵐ[P ⊗ₘ K] (fun z => B (F z)) :=
    hpres.quasiMeasurePreserving.ae_eq hs
  have ho : fisherInformation (kernelScore s K) =
      fisherInformation (conditionalScore (jointScore s K) measurable_snd.comap_le) :=
    selfAdjoint_eq_of_quadratic_eq (fisherInformation_selfAdjoint _)
      (fisherInformation_selfAdjoint _) (kernelScore_fisher_quadratic s K)
  have hc := secondMoment_congr_ae
    ((jointScore s K).memLp.condExp (m := (inferInstance : MeasurableSpace Y).comap Prod.snd) (by norm_num))
    ((hF.continuousLinearMap_comp B).condExp
      (m := (inferInstance : MeasurableSpace Y).comap Prod.snd) (by norm_num))
    (condExp_congr_ae (m := (inferInstance : MeasurableSpace Y).comap Prod.snd) hsJ)
  rw [ho, ← secondMoment_score]
  change secondMoment
    ((P ⊗ₘ K)[(jointScore s K).toFun | (inferInstance : MeasurableSpace Y).comap Prod.snd]) _ = _
  rw [hc, conditional_secondMoment_linearResidual measurable_snd.comap_le hF B]
  have hsecond : secondMoment F hF = secondMoment f hf :=
    secondMoment_comp_measurePreserving f hf Prod.fst hpres
  rw [hsecond]

namespace DQMDensityModel
variable {μ : Measure X} [SigmaFinite μ] [NeZero μ] {U : Set (E p)}

/-- Complete dominated DQM models inherit the exact actual-output residual identity. -/
theorem sigmaFiniteKernelOutput_fisher_decomposition (M : DQMDensityModel μ U)
    (K : Kernel X Y) [IsMarkovKernel K] (θ : U) :
    ∃ hr : MemLp (fun z : X × Y => ((M.sigmaFiniteKernelOutput K).score θ).toFun z.2 -
        (M.score θ).toFun z.1) 2
        ((μ.withDensity (fun x => (M.density θ.val x : ENNReal))) ⊗ₘ K),
      fisherInformation (M.score θ) = fisherInformation ((M.sigmaFiniteKernelOutput K).score θ) +
        secondMoment (fun z : X × Y => ((M.sigmaFiniteKernelOutput K).score θ).toFun z.2 -
          (M.score θ).toFun z.1) hr :=
  fisherInformation_decomposition_of_conditionalScore (M.score θ) K _
    (M.sigmaFiniteKernelOutput_law K θ) (M.sigmaFiniteKernelOutput_score_condExp K θ)

end DQMDensityModel

namespace DQMDensityModel
variable {μ : Measure X} [SigmaFinite μ] {U : Set (E p)} {n : ℕ}

/-- One actual iid output DQM model has the exact nI decomposition at every parameter.
The residual uses the canonical conditional sum-score under the actual joint law. -/
theorem exists_iidKernelOutput_information_decomposition (M : DQMDensityModel μ U)
    (K : Kernel (Fin n → X) Y) [IsMarkovKernel K] (θ₀ : U) :
    ∃ N : DQMDensityModel (((iidLaw μ n).toFinite ⊗ₘ K).map Prod.snd) U,
      (∀ θ : U, (((iidLaw μ n).toFinite ⊗ₘ K).map Prod.snd).withDensity
        (fun y => (N.density θ.val y : ENNReal)) =
          K ∘ₘ iidLaw (μ.withDensity (fun x => (M.density θ.val x : ENNReal))) n) ∧
      (∀ θ : U, (n : ℝ) • fisherInformation (M.score θ) =
        fisherInformation (N.score θ) +
          secondMoment (kernelScoreResidual (iidScore (M.score θ) n) K)
            (kernelScoreResidual_memLp (iidScore (M.score θ) n) K)) := by
  obtain ⟨N, hl, hI⟩ := M.exists_iidKernelOutput_fisher K θ₀
  refine ⟨N, hl, ?_⟩
  intro θ
  rw [hI θ, ← iidScore_fisher (M.score θ) n]
  exact kernelScore_fisher_decomposition (iidScore (M.score θ) n) K

end DQMDensityModel

end FormalDP
end

end
