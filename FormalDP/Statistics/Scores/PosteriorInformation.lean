import FormalDP.Probability.PosteriorKernel
import FormalDP.Statistics.Scores.ProjectedField
import FormalDP.Statistics.Scores.Posterior
import FormalDP.Statistics.Scores.ProductProjection

/-!
# Fisher information of channels with a product posterior

The contribution of a site is computed by averaging all other inputs
at the parameter under consideration. The mixed channels have the same
output law. The product posterior gives the orthogonality that turns
the additive score identity into a matrix information identity.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
namespace FormalDP

variable {ι Y : Type*} [Fintype ι] [MeasurableSpace Y]
    {D : ι → Type*} [∀ i, MeasurableSpace (D i)] {p : ℕ}
    (ν : ∀ i, Measure (D i)) [∀ i, IsProbabilityMeasure (ν i)]
    (K : Kernel (∀ i, D i) Y) [IsMarkovKernel K]

local notation "R" => (Measure.pi ν ⊗ₘ K)
local notation "F" => MeasurableSpace.comap (Prod.snd (β := Y)) inferInstance
local notation "S" => (fun i => MeasurableSpace.comap
    (fun z : ((j : ι) → D j) × Y => Prod.fst z i) inferInstance)
local notation "Kᵢ" => fun i => averagedKernel (recordContextKernel K i) (Measure.pi ν)

namespace HasProductPosterior

private theorem data_preserving (i : ι) :
    MeasurePreserving (fun z : ((i : ι) → D i) × Y => z.1 i) R (ν i) :=
  (measurePreserving_eval ν i).comp
    (show MeasurePreserving Prod.fst R (Measure.pi ν) from
      ⟨measurable_fst, Measure.fst_compProd _ _⟩)

private theorem data_independent : iIndep S R := by
  apply (iIndepFun_iff_iIndep _ _ _).1
  apply (iIndepFun_iff_map_fun_eq_pi_map
    (fun i => (data_preserving ν K i).measurable.aemeasurable)).2
  change (R).map Prod.fst = Measure.pi (fun i => (R).map (fun z => z.1 i))
  rw [show (R).map Prod.fst = Measure.pi ν from Measure.fst_compProd _ _]
  exact congrArg Measure.pi (funext fun i => (data_preserving ν K i).map_eq.symm)

private def dataScore (i : ι) (s : Score (ν i) p) : Score R p where
  toFun z := s.toFun (z.1 i)
  memLp := s.memLp.comp_measurePreserving (data_preserving ν K i)
  centered := by
    have h := data_preserving ν K i
    have e := integral_map h.measurable.aemeasurable
      (show AEStronglyMeasurable s.toFun _ by rw [h.map_eq]; exact s.memLp.aestronglyMeasurable)
    rw [h.map_eq] at e
    exact e.symm.trans s.centered

private theorem score_local (i : ι) (s : Score (ν i) p) :
    AEStronglyMeasurable[S i] (dataScore ν K i s).toFun R := by
  let e := fun z : ((j : ι) → D j) × Y => z.1 i
  have he : Measurable[S i] e := Measurable.of_comap_le le_rfl
  have h := s.memLp.aestronglyMeasurable
  exact ⟨h.mk _ ∘ e, h.stronglyMeasurable_mk.comp_measurable he,
    (data_preserving ν K i).quasiMeasurePreserving.ae h.ae_eq_mk⟩

variable [DecidableEq ι]

/-- The second moment of each projected term on the joint law is exactly
the information in the channel averaging all other coordinates. -/
private theorem site_information (i : ι) (s : Score (ν i) p) :
    secondMoment (R[(fun z : ((j : ι) → D j) × Y => s.toFun (z.1 i)) | F])
      ((s.memLp.comp_measurePreserving (data_preserving ν K i)).condExp (by norm_num)) =
      fisherInformation (kernelScore s (Kᵢ i)) := by
  have h : MeasurePreserving Prod.snd R (Kᵢ i ∘ₘ ν i) :=
    ⟨measurable_snd, (Measure.snd_compProd _ _).trans (independentRecord_mixture ν K i).symm⟩
  rw [← secondMoment_score, ← secondMoment_comp_measurePreserving _ _ _ h]
  exact secondMoment_congr_ae _ _ (independentRecord_projection ν K i s).symm

variable {ν K}

/-- Conditional cross moments are products of output-measurable scores
on the individual mixed channels. -/
theorem conditional_cross (h : HasProductPosterior ν K) (s : ∀ i, Score (ν i) p)
    {i j : ι} (hij : i ≠ j) (a b : E p) :
    R[(fun z : ((k : ι) → D k) × Y =>
      ⟪(s i).toFun (z.1 i), a⟫ * ⟪(s j).toFun (z.1 j), b⟫) | F] =ᵐ[R]
      fun z => ⟪(kernelScore (s i) (Kᵢ i)).toFun z.2, a⟫ *
        ⟪(kernelScore (s j) (Kᵢ j)).toFun z.2, b⟫ := by
  have he := PublicTranscript.PosteriorFactors.projected_score_product h measurable_snd.comap_le
    (fun k => ((measurable_pi_apply k).comp measurable_fst).comap_le)
    (fun k => dataScore ν K k (s k)) (fun k => score_local ν K k (s k)) hij a b
  refine he.trans ?_
  filter_upwards [independentRecord_projection ν K i (s i),
    independentRecord_projection ν K j (s j)] with z hi hj
  exact congrArg₂ (· * ·) (congrArg (fun v => ⟪v,a⟫) hi.symm) (congrArg (fun v => ⟪v,b⟫) hj.symm)

/-- In particular all mixed moments vanish on the original output law,
in arbitrary left and right directions. -/
theorem cross_eq_zero (h : HasProductPosterior ν K) (s : ∀ i, Score (ν i) p)
    {i j : ι} (hij : i ≠ j) (a b : E p) :
    ∫ y, ⟪(kernelScore (s i) (Kᵢ i)).toFun y, a⟫ *
      ⟪(kernelScore (s j) (Kᵢ j)).toFun y, b⟫ ∂(Measure.pi ν).bind K = 0 := by
  have he := PublicTranscript.PosteriorFactors.projected_score_orthogonal h measurable_snd.comap_le
    (fun k => ((measurable_pi_apply k).comp measurable_fst).comap_le)
    (data_independent ν K) (fun k => dataScore ν K k (s k)) (fun k => score_local ν K k (s k))
    hij a b
  have ho : (R).map Prod.snd = (Measure.pi ν).bind K := Measure.snd_compProd _ _
  rw [← ho, integral_map measurable_snd.aemeasurable]
  · refine (integral_congr_ae ?_).trans he
    filter_upwards [independentRecord_projection ν K i (s i),
      independentRecord_projection ν K j (s j)] with z hi hj
    exact congrArg₂ (· * ·) (congrArg (fun v => ⟪v,a⟫) hi) (congrArg (fun v => ⟪v,b⟫) hj)
  · exact (((kernelScore_stronglyMeasurable _ _).inner (𝕜 := ℝ) stronglyMeasurable_const).fun_mul
      ((kernelScore_stronglyMeasurable _ _).inner (𝕜 := ℝ) stronglyMeasurable_const)).aestronglyMeasurable

/-- Corollary A.4 for an arbitrary channel with independent input and
product posterior. No domination of the output laws is required. -/
theorem fisher_eq_sum (h : HasProductPosterior ν K) (s : ∀ i, Score (ν i) p) :
    fisherInformation (kernelScore (independentScore ν s) K) =
      ∑ i, fisherInformation (kernelScore (s i) (Kᵢ i)) := by
  have he := PublicTranscript.PosteriorFactors.secondMoment_condExp_sum h measurable_snd.comap_le
    (fun i => ((measurable_pi_apply i).comp measurable_fst).comap_le)
    (data_independent ν K) (fun i => dataScore ν K i (s i)) (fun i => score_local ν K i (s i))
  have hs : MeasurePreserving Prod.snd R (K ∘ₘ Measure.pi ν) :=
    ⟨measurable_snd, Measure.snd_compProd _ _⟩
  rw [← secondMoment_score, ← secondMoment_comp_measurePreserving _ _ _ hs]
  refine Eq.trans ?_ (he.trans (Finset.sum_congr rfl fun i _ => site_information ν K i (s i)))
  exact secondMoment_congr_ae _ _ (Filter.EventuallyEq.of_eq
    (kernelScore_comp_snd (independentScore ν s) K))

end HasProductPosterior
/-- The contribution of a single input is measurable as its law, score,
and the other input laws vary. No posterior independence is needed for
this statement. -/
theorem independentRecord_information_measurable [DecidableEq ι]
    {Θ : Type*} [MeasurableSpace Θ] [MeasurableSpace.CountableOrCountablyGenerated Θ Y]
    (μ : Θ → ∀ i, Measure (D i)) [∀ θ i, IsProbabilityMeasure (μ θ i)]
    (hm : ∀ i, Measurable (fun θ => μ θ i)) (i : ι) (s : ∀ θ, Score (μ θ i) p)
    (hs : Measurable (fun z : Θ × D i => (s z.1).toFun z.2)) :
    StronglyMeasurable (fun θ => operatorMatrix p (fisherInformation
      (kernelScore (s θ) (averagedKernel (recordContextKernel K i) (Measure.pi (μ θ)))))) := by
  let L : Kernel Θ (∀ i, D i) :=
    ⟨fun θ => Measure.pi (μ θ), measurable_pi_probability μ hm⟩
  letI : IsMarkovKernel L :=
    ⟨fun θ => inferInstanceAs (IsProbabilityMeasure (Measure.pi (μ θ)))⟩
  let J := fun θ => Measure.pi (μ θ) ⊗ₘ K
  have hJ : Measurable J := by
    have he : J = ⇑((Kernel.id ×ₖ K) ∘ₖ L) := by
      funext θ
      rw [Kernel.comp_apply]
      exact Measure.compProd_eq_comp_prod _ _
    rw [he]
    exact Kernel.measurable _
  let f (θ : Θ) (z : ((k : ι) → D k) × Y) := (s θ).toFun (z.1 i)
  have hf : Measurable (Function.uncurry f) :=
    hs.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp
      (measurable_fst.comp measurable_snd)))
  have h2 (θ : Θ) : MemLp (f θ) 2 (J θ) :=
    (s θ).memLp.comp_measurePreserving (HasProductPosterior.data_preserving (μ θ) K i)
  convert! secondMoment_condExp_stronglyMeasurable J hJ measurable_snd f hf h2 using 1
  funext θ
  exact congrArg (operatorMatrix p)
    (HasProductPosterior.site_information (μ θ) K i (s θ)).symm

end FormalDP
end
