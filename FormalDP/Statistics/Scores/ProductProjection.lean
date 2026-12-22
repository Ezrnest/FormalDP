import FormalDP.Statistics.Scores.TestProducts

/-!
# Scores of an observation of independent inputs

Keeping all but one input law fixed gives a family of marginal channels
whose scores sum to the score of the observation. This assertion requires
no independence conditional on the observation.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
open Filter Topology
variable {ι Y : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Y]
    {D : ι → Type*} [∀ i, MeasurableSpace (D i)] {p : ℕ}

section Fixed
variable (ν : (i : ι) → Measure (D i)) [∀ i, IsProbabilityMeasure (ν i)]
    (K : Kernel ((i : ι) → D i) Y) [IsMarkovKernel K]
local notation "R" => (Measure.pi ν ⊗ₘ K)
local notation "F" => MeasurableSpace.comap (Prod.snd (β := Y)) inferInstance
local notation "Kᵢ" => fun i => averagedKernel (recordContextKernel K i) (Measure.pi ν)

/-- Vary one input marginal, freezing all other laws at their original
values. Averaging the background first gives exactly the same observation. -/
theorem independentRecord_replace (i : ι) (ρ : Measure (D i)) [IsProbabilityMeasure ρ] :
    Kᵢ i ∘ₘ ρ = K ∘ₘ Measure.pi (Function.update ν i ρ) := by
  rw [averagedKernel_measure_comp, ← pi_dependent_update_replace ν i ρ]
  ext A hA
  rw [Measure.bind_apply hA (Kernel.aemeasurable _), Measure.bind_apply hA (Kernel.aemeasurable _),
    lintegral_map (K.measurable_coe hA) (measurable_dependent_update i)]
  rfl

/-- The averaged channel projects the score of one raw input onto the
observation in the joint experiment containing all inputs. -/
theorem independentRecord_projection (i : ι) (s : Score (ν i) p) :
    (kernelScore s (Kᵢ i)).toFun ∘ Prod.snd =ᵐ[R]
      R[(fun z : ((j : ι) → D j) × Y => s.toFun (z.1 i)) | F] := by
  have h := condExp_comp_measurePreserving (measurePreserving_independentRecord ν K i)
    measurable_snd.comap_le ((jointScore s (Kᵢ i)).memLp.integrable (by norm_num))
  rw [MeasurableSpace.comap_comp] at h
  refine EventuallyEq.trans ?_ h
  exact Eventually.of_forall fun z => congrFun (kernelScore_comp_snd s (Kᵢ i)) (z.1 i, z.2)

/-- An almost-everywhere identity on the observation law, before taking
second moments. It also holds for channels coupling arbitrary inputs. -/
theorem independentRecord_sum (s : ∀ i, Score (ν i) p) :
    (kernelScore (independentScore ν s) K).toFun =ᵐ[K ∘ₘ Measure.pi ν]
      fun y => ∑ i, (kernelScore (s i) (Kᵢ i)).toFun y := by
  let f (i : ι) (z : ((j : ι) → D j) × Y) := (s i).toFun (z.1 i)
  have hfst : MeasurePreserving Prod.fst R (Measure.pi ν) :=
    ⟨measurable_fst, Measure.fst_compProd _ _⟩
  have hi (i : ι) : Integrable (f i) R :=
    ((s i).memLp.comp_measurePreserving ((measurePreserving_eval ν i).comp hfst)).integrable
      (by norm_num)
  have hm : Measurable (fun y => ∑ i, (kernelScore (s i) (Kᵢ i)).toFun y) :=
    Finset.measurable_fun_sum _ fun i _ => (kernelScore_stronglyMeasurable _ _).measurable
  have hh : (Measure.pi ν ⊗ₘ K).map Prod.snd = K ∘ₘ Measure.pi ν := Measure.snd_compProd _ _
  rw [← congrArg ae hh]
  apply (ae_map_iff measurable_snd.aemeasurable (measurableSet_eq_fun
    (kernelScore_stronglyMeasurable _ _).measurable hm)).mpr
  have hs : (fun z : ((j : ι) → D j) × Y => (independentScore ν s).toFun z.1) = ∑ i, f i := by
    funext z
    simp only [f, independentScore, Finset.sum_apply]
  have hsum : (kernelScore (independentScore ν s) K).toFun ∘ Prod.snd =ᵐ[R]
      ∑ i, R[f i | F] := by
    rw [kernelScore_comp_snd]
    change R[(fun z : ((j : ι) → D j) × Y => (independentScore ν s).toFun z.1) | F] =ᵐ[R] _
    rw [hs]
    exact condExp_finsetSum (fun i _ => hi i) _
  filter_upwards [hsum, ae_all_iff.mpr (fun i => independentRecord_projection ν K i (s i))]
    with z h₁ h₂
  refine h₁.trans ?_
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => (h₂ i).symm

end Fixed

namespace HasTestScoreAt
variable {θ : E p} (P : (i : ι) → E p → Measure (D i))
    [∀ i x, IsProbabilityMeasure (P i x)]
    (s : (i : ι) → Score (P i θ) p)
    (K : Kernel ((i : ι) → D i) Y) [IsMarkovKernel K]
local notation "ν" => (fun i => P i θ)
local notation "Kᵢ" => fun i => averagedKernel (recordContextKernel K i) (Measure.pi ν)

/-- At the base point, the conditional score contribution of input i
is the test derivative of the actual observation law obtained by varying
only marginal i. -/
theorem one_marginal (i : ι) (hi : HasTestScoreAt (P i) θ (s i)) :
    let Q := fun x => K ∘ₘ Measure.pi (Function.update ν i (P i x))
    ∃ r : Score (Q θ) p, HasTestScoreAt Q θ r ∧
      r.toFun = (kernelScore (s i) (Kᵢ i)).toFun ∧
      fisherInformation r = fisherInformation (kernelScore (s i) (Kᵢ i)) := by
  intro Q
  have he (x : E p) : Kᵢ i ∘ₘ P i x = Q x := independentRecord_replace ν K i (P i x)
  letI : IsProbabilityMeasure (Q θ) := (he θ) ▸ inferInstanceAs (IsProbabilityMeasure (Kᵢ i ∘ₘ P i θ))
  exact (hi.kernel (Kᵢ i)).exists_congr (Eventually.of_forall he)

/-- Identification on any locally equivalent presentation of the output
experiment. No assumptions on its dominating measure are needed. -/
theorem independent_kernel_sum (hs : ∀ i, HasTestScoreAt (P i) θ (s i))
    {Q : E p → Measure Y} {r : Score (Q θ) p} (hr : HasTestScoreAt Q θ r)
    (he : (fun x => K ∘ₘ Measure.pi (fun i => P i x)) =ᶠ[𝓝 θ] Q) :
    r.toFun =ᵐ[Q θ] fun y => ∑ i, (kernelScore (s i) (Kᵢ i)).toFun y := by
  rw [← congrArg ae he.eq_of_nhds]
  exact (((independent P s hs).kernel K).unique hr he).symm.trans (independentRecord_sum ν K s)

end HasTestScoreAt


end FormalDP
end
