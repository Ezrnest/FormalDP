import FormalDP.Statistics.Scores.Moments.SecondMoment
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Disintegration.Unique
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen

/-!
# Measurable fields of projected score moments

Disintegrate the joint law of the output and the vector to be projected.
The version of the conditional mean is jointly measurable and agrees with
the projection almost surely for each parameter separately.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace FormalDP
variable {Θ Ω Y : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω] [MeasurableSpace Y]
    [MeasurableSpace.CountableOrCountablyGenerated Θ Y] {p : ℕ}
    (R : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (R θ)] (hR : Measurable R)
    {G : Ω → Y} (hG : Measurable G) (f : Θ → Ω → E p)
    (hf : Measurable (Function.uncurry f))
include hR hG hf

/-- A common measurable version for a parameterized conditional expectation.
Only the vector values require disintegration, even for an arbitrary underlying
sample space. -/
theorem exists_measurable_condExp_field (hi : ∀ θ, Integrable (f θ) (R θ)) :
    ∃ U : Θ × Y → E p, Measurable U ∧ ∀ θ,
      (fun z => U (θ, G z)) =ᵐ[R θ] (R θ)[f θ | MeasurableSpace.comap G inferInstance] := by
  let K : Kernel Θ Ω := ⟨R, hR⟩
  letI : IsMarkovKernel K := ⟨fun θ => inferInstanceAs (IsProbabilityMeasure (R θ))⟩
  let mark : Θ × Ω → Y × E p := fun z => (G z.2, f z.1 z.2)
  have hm : Measurable mark := (hG.comp measurable_snd).prodMk hf
  let L := (Kernel.id ×ₖ K).map mark
  letI : IsMarkovKernel L := Kernel.IsMarkovKernel.map _ hm
  let U (z : Θ × Y) := ∫ v, v ∂L.condKernel z
  refine ⟨U, (stronglyMeasurable_id.integral_kernel (κ := L.condKernel)).measurable, ?_⟩
  intro θ
  have he : L θ = (R θ).map (fun z => (G z, f θ z)) := by
    unfold L
    rw [Kernel.map_apply _ hm, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
      Measure.map_map hm measurable_prodMk_left]
    rfl
  have hmarg : L.fst θ = (R θ).map G := by
    rw [Kernel.fst_apply, he, ← Measure.fst, Measure.fst_map_prodMk hG]
    exact hf.comp measurable_prodMk_left
  have hc := Kernel.condKernel_apply_eq_condKernel L θ
  simp only [hmarg, he] at hc
  refine Filter.EventuallyEq.trans ?_ (condExp_ae_eq_integral_condDistrib' hG (hi θ)).symm
  filter_upwards [ae_of_ae_map hG.aemeasurable hc] with z hz
  rw [condDistrib]
  exact congrArg (fun m : Measure (E p) => ∫ v, v ∂m) hz

/-- The covariance matrix of the conditional mean is measurable even
if the chosen versions of the individual projections are unrelated. -/
theorem secondMoment_condExp_stronglyMeasurable (h2 : ∀ θ, MemLp (f θ) 2 (R θ)) :
    StronglyMeasurable (fun θ => operatorMatrix p
      (secondMoment ((R θ)[f θ | MeasurableSpace.comap G inferInstance]) ((h2 θ).condExp (by norm_num)))) := by
  obtain ⟨U, hu, he⟩ := exists_measurable_condExp_field R hR hG f hf
    (fun θ => (h2 θ).integrable (by norm_num))
  let K : Kernel Θ Ω := ⟨R, hR⟩
  letI : IsMarkovKernel K := ⟨fun θ => inferInstanceAs (IsProbabilityMeasure (R θ))⟩
  letI : MeasurableSpace (Matrix (Fin p) (Fin p) ℝ) :=
    inferInstanceAs (MeasurableSpace (Fin p → Fin p → ℝ))
  letI : BorelSpace (Matrix (Fin p) (Fin p) ℝ) :=
    inferInstanceAs (BorelSpace (Fin p → Fin p → ℝ))
  letI : SecondCountableTopology (Matrix (Fin p) (Fin p) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin p → Fin p → ℝ))
  letI : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin p) (Fin p) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin p → Fin p → ℝ))
  apply Measurable.stronglyMeasurable
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  simp_rw [secondMoment_matrix_apply]
  have hc (k : Fin p) : Measurable (fun z : Θ × Ω => U (z.1, G z.2) k) :=
    (PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin p => ℝ) k).continuous.measurable.comp
      (hu.comp (measurable_fst.prodMk (hG.comp measurable_snd)))
  have hm : Measurable (fun θ => ∫ z, U (θ, G z) i * U (θ, G z) j ∂K θ) :=
    ((hc i).fun_mul (hc j)).stronglyMeasurable.integral_kernel_prod_right.measurable
  convert! hm using 1
  funext θ
  symm
  apply integral_congr_ae
  filter_upwards [he θ] with z hz
  rw [hz]

end FormalDP
end
