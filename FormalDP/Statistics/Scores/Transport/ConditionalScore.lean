import FormalDP.Statistics.Scores.Conditional
import FormalDP.Statistics.Scores.Moments.SecondMoment
import Mathlib.Probability.Kernel.Composition.Lemmas

/-!
# Statistics / Scores / Transport / ConditionalScore

Pairing with output tests identifies conditional scores under transport and recovery.
-/

section

/-! L² test-function pairings for the conditional output score. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
namespace FormalDP

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {P : Measure X} [IsProbabilityMeasure P] {p : ℕ}

/-- Strongly measurable tests admit the conditional pull-out directly. -/
theorem kernelScore_pairing_stronglyMeasurable (s : Score P p) (K : Kernel X Y)
    [IsMarkovKernel K] (a : E p) {g : Y → ℝ} (hg : MemLp g 2 (K ∘ₘ P))
    (hgm : StronglyMeasurable g) :
    (∫ y, ⟪(kernelScore s K).toFun y, a⟫ * g y ∂(K ∘ₘ P)) =
      ∫ z : X × Y, ⟪s.toFun z.1, a⟫ * g z.2 ∂(P ⊗ₘ K) := by
  have htest : MemLp (fun z : X × Y => g z.2) 2 (P ⊗ₘ K) :=
    hg.comp_measurePreserving ⟨measurable_snd, Measure.snd_compProd P K⟩
  have hs : MemLp (fun z : X × Y => ⟪s.toFun z.1, a⟫) 2 (P ⊗ₘ K) :=
    (jointScore s K).memLp.inner_const a
  have he := conditionalScore_inner (jointScore s K) measurable_snd.comap_le a
  have ho : (fun z : X × Y => ⟪(kernelScore s K).toFun z.2, a⟫) =ᵐ[P ⊗ₘ K]
      (P ⊗ₘ K)[(fun z => ⟪s.toFun z.1, a⟫) |
        (inferInstance : MeasurableSpace Y).comap Prod.snd] := by
    filter_upwards [he] with z hz
    exact (congrArg (fun v : E p => ⟪v, a⟫)
      (congrFun (kernelScore_comp_snd s K) z)).trans hz
  have hi := integrable_product_of_memLp_two ((kernelScore s K).memLp.inner_const a) hg
  have hm : AEStronglyMeasurable (fun y => ⟪(kernelScore s K).toFun y, a⟫ * g y)
      ((P ⊗ₘ K).map Prod.snd) := by
    change AEStronglyMeasurable _ (P ⊗ₘ K).snd
    rw [Measure.snd_compProd]
    exact hi.aestronglyMeasurable
  have hmap := integral_map measurable_snd.aemeasurable hm
  change (∫ y, ⟪(kernelScore s K).toFun y, a⟫ * g y ∂(P ⊗ₘ K).snd) = _ at hmap
  rw [Measure.snd_compProd] at hmap
  rw [hmap]
  calc
    _ = ∫ z, (P ⊗ₘ K)[(fun z => ⟪s.toFun z.1, a⟫) |
        (inferInstance : MeasurableSpace Y).comap Prod.snd] z * g z.2 ∂(P ⊗ₘ K) := by
      apply integral_congr_ae
      filter_upwards [ho] with z hz
      rw [hz]
    _ = _ := integral_condExp_pairing measurable_snd.comap_le hs htest
      (hgm.comp_measurable (comap_measurable Prod.snd)).aestronglyMeasurable

/-- Every L² output test is allowed: the result is independent of measurable representatives. -/
theorem kernelScore_pairing (s : Score P p) (K : Kernel X Y) [IsMarkovKernel K]
    (a : E p) {g : Y → ℝ} (hg : MemLp g 2 (K ∘ₘ P)) :
    (∫ y, ⟪(kernelScore s K).toFun y, a⟫ * g y ∂(K ∘ₘ P)) =
      ∫ z : X × Y, ⟪s.toFun z.1, a⟫ * g z.2 ∂(P ⊗ₘ K) := by
  let g' := hg.aestronglyMeasurable.mk g
  have he : g =ᵐ[K ∘ₘ P] g' := hg.aestronglyMeasurable.ae_eq_mk
  have hg' : MemLp g' 2 (K ∘ₘ P) := hg.ae_eq he
  have hp : (fun z : X × Y => g z.2) =ᵐ[P ⊗ₘ K] fun z => g' z.2 :=
    (show MeasurePreserving (Prod.snd : X × Y → Y) (P ⊗ₘ K) (K ∘ₘ P) from
      ⟨measurable_snd, Measure.snd_compProd P K⟩).quasiMeasurePreserving.ae_eq he
  calc
    _ = ∫ y, ⟪(kernelScore s K).toFun y, a⟫ * g' y ∂(K ∘ₘ P) := by
      apply integral_congr_ae
      filter_upwards [he] with y hy
      rw [hy]
    _ = ∫ z : X × Y, ⟪s.toFun z.1, a⟫ * g' z.2 ∂(P ⊗ₘ K) :=
      kernelScore_pairing_stronglyMeasurable s K a hg' hg.aestronglyMeasurable.stronglyMeasurable_mk
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hp] with z hz
      rw [hz]
end FormalDP
end

end

section

/-! Joint experiment transport identifies actual output Fisher information.
Equal output marginals alone are not sufficient: input scores must also be transported. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
namespace FormalDP

/-- Equality against all L² tests identifies Fisher information, including after
an exact change in the name of the probability law. -/
theorem fisherInformation_eq_of_pairings {Y : Type*} [MeasurableSpace Y]
    {P Q : Measure Y} {p : ℕ} (s : Score P p) (t : Score Q p) (he : P = Q)
    (h : ∀ a : E p, ∀ g : Y → ℝ, MemLp g 2 P →
      (∫ y, ⟪s.toFun y, a⟫ * g y ∂P) = ∫ y, ⟪t.toFun y, a⟫ * g y ∂Q) :
    fisherInformation s = fisherInformation t := by
  subst Q
  have hop : scoreDirectionOperator s = scoreDirectionOperator t := by
    apply ContinuousLinearMap.ext
    intro a
    apply ext_inner_right ℝ
    intro g
    rw [L2.inner_def, L2.inner_def]
    have hs := scoreDirectionOperator_coe s a
    have ht := scoreDirectionOperator_coe t a
    calc
      _ = ∫ y, ⟪s.toFun y, a⟫ * g y ∂P := by
        apply integral_congr_ae
        filter_upwards [hs] with y hy
        simp only [RCLike.inner_apply, conj_trivial]
        rw [hy, mul_comm]
      _ = ∫ y, ⟪t.toFun y, a⟫ * g y ∂P := h a g (Lp.memLp g)
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [ht] with y hy
        simp only [RCLike.inner_apply, conj_trivial]
        rw [hy, mul_comm]
  rw [← scoreDirectionOperator_gram s, ← scoreDirectionOperator_gram t, hop]

/-- A score-preserving map of the full input/output experiment preserves released Fisher. -/
theorem kernelScore_fisher_eq_of_joint_map {X C Y : Type*}
    [MeasurableSpace X] [MeasurableSpace C] [MeasurableSpace Y]
    {P : Measure X} {Q : Measure C} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {p : ℕ} (s : Score P p) (t : Score Q p) (K : Kernel X Y) (L : Kernel C Y)
    [IsMarkovKernel K] [IsMarkovKernel L] (f : X → C)
    (hj : MeasurePreserving (fun z : X × Y => (f z.1, z.2)) (P ⊗ₘ K) (Q ⊗ₘ L))
    (hl : K ∘ₘ P = L ∘ₘ Q) (hs : s.toFun =ᵐ[P] fun x => t.toFun (f x)) :
    fisherInformation (kernelScore s K) = fisherInformation (kernelScore t L) := by
  apply fisherInformation_eq_of_pairings _ _ hl
  intro a g hg
  have hg' : MemLp g 2 (L ∘ₘ Q) := hl ▸ hg
  rw [kernelScore_pairing s K a hg, kernelScore_pairing t L a hg']
  have hi : Integrable (fun z : C × Y => ⟪t.toFun z.1, a⟫ * g z.2) (Q ⊗ₘ L) :=
    integrable_product_of_memLp_two ((jointScore t L).memLp.inner_const a)
      (hg'.comp_measurePreserving ⟨measurable_snd, Measure.snd_compProd Q L⟩)
  have hm := integral_map hj.measurable.aemeasurable (hj.map_eq.symm ▸ hi.aestronglyMeasurable)
  rw [hj.map_eq] at hm
  rw [hm]
  apply integral_congr_ae
  have hf := (show MeasurePreserving (Prod.fst : X × Y → X) (P ⊗ₘ K) P from
    ⟨measurable_fst, Measure.fst_compProd P K⟩).quasiMeasurePreserving.ae_eq hs
  filter_upwards [hf] with z hz
  change s.toFun z.1 = t.toFun (f z.1) at hz
  rw [hz]

/-- Renaming an input law and changing a score on a null set preserves every iid
released Fisher operator, including the empty dataset. -/
theorem iidKernelScore_fisher_congr {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {p n : ℕ}
    (s : Score P p) (t : Score Q p) (he : P = Q) (hs : s.toFun =ᵐ[Q] t.toFun)
    (K : Kernel (Dataset X n) Y) [IsMarkovKernel K] :
    fisherInformation (kernelScore (iidScore s n) K) =
      fisherInformation (kernelScore (iidScore t n) K) := by
  subst Q
  apply kernelScore_fisher_eq_of_joint_map (iidScore s n) (iidScore t n) K K id
    (by
      convert MeasurePreserving.id (iidLaw P n ⊗ₘ K) using 1
      funext z
      cases z
      rfl) rfl
  have hi (i : Fin n) : ∀ᵐ S ∂iidLaw P n, s.toFun (S i) = t.toFun (S i) :=
    (measurePreserving_eval (fun _ : Fin n => P) i).quasiMeasurePreserving.ae_eq hs
  filter_upwards [Filter.eventually_all.mpr hi] with S hS
  change (∑ i : Fin n, s.toFun (S i)) = ∑ i : Fin n, t.toFun (S i)
  exact Finset.sum_congr rfl fun i _ => hS i

end FormalDP
end

end

section

/-! A measurable output statistic that retains the actual output score retains Fisher.
This allows finite-dimensional reduction without regularity of the output sigma algebra. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
namespace FormalDP
variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  {P : Measure X} [IsProbabilityMeasure P] {p : ℕ}

/-- Postprocessing preserves released Fisher if the output score can be recovered
from the statistic. This statement allows arbitrary measurable spaces. -/
theorem kernelScore_fisher_of_recover (s : Score P p) (K : Kernel X Y) [IsMarkovKernel K]
    (L : Kernel X Z) [IsMarkovKernel L] (f : Y → Z) (hf : Measurable f)
    (hL : L = K.map f) (g : Z → E p) (hg : StronglyMeasurable g)
    (hscore : ∀ y, g (f y) = (kernelScore s K).toFun y) :
    fisherInformation (kernelScore s L) = fisherInformation (kernelScore s K) := by
  let Q := K ∘ₘ P
  have hgf : (fun y => g (f y)) = (kernelScore s K).toFun := funext hscore
  have hgLp : MemLp g 2 (Q.map f) :=
    (memLp_map_measure_iff hg.aestronglyMeasurable hf.aemeasurable).mpr
      (by change MemLp (fun y => g (f y)) 2 Q; rw [hgf]; exact (kernelScore s K).memLp)
  let t : Score (Q.map f) p := {
    toFun := g
    memLp := hgLp
    centered := by
      rw [integral_map hf.aemeasurable hg.aestronglyMeasurable]
      change (∫ y, (fun y => g (f y)) y ∂Q) = 0
      rw [hgf]
      exact (kernelScore s K).centered }
  have ht : fisherInformation t = fisherInformation (kernelScore s K) := by
    apply selfAdjoint_eq_of_quadratic_eq (fisherInformation_selfAdjoint _) (fisherInformation_selfAdjoint _)
    intro a
    rw [fisherInformation_quadratic, fisherInformation_quadratic,
      integral_map hf.aemeasurable (hgLp.inner_const a).integrable_sq.aestronglyMeasurable]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y => congrArg (fun v : E p => ⟪v, a⟫ ^ 2) (hscore y)
  have hl : Q.map f = L ∘ₘ P := by rw [hL]; exact Measure.map_comp P K hf
  have hj : MeasurePreserving (Prod.map id f) (P ⊗ₘ K) (P ⊗ₘ L) := by
    refine ⟨measurable_id.prodMap hf, ?_⟩
    rw [hL, Measure.compProd_map hf]
  have he : fisherInformation t = fisherInformation (kernelScore s L) := by
    apply fisherInformation_eq_of_pairings _ _ hl
    intro a b hb
    have hbL : MemLp b 2 (L ∘ₘ P) := hl ▸ hb
    have hbc : MemLp (fun y => b (f y)) 2 Q :=
      hb.comp_measurePreserving ⟨hf, rfl⟩
    have hi := integrable_product_of_memLp_two (t.memLp.inner_const a) hb
    have hji : Integrable (fun z : X × Z => ⟪s.toFun z.1, a⟫ * b z.2) (P ⊗ₘ L) :=
      integrable_product_of_memLp_two ((jointScore s L).memLp.inner_const a)
        (hbL.comp_measurePreserving ⟨measurable_snd, Measure.snd_compProd P L⟩)
    rw [integral_map hf.aemeasurable hi.aestronglyMeasurable]
    calc
      _ = ∫ y, ⟪(kernelScore s K).toFun y, a⟫ * b (f y) ∂Q := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun y => congrArg (fun v : E p => ⟪v, a⟫ * b (f y)) (hscore y)
      _ = ∫ z : X × Y, ⟪s.toFun z.1, a⟫ * b (f z.2) ∂(P ⊗ₘ K) :=
        kernelScore_pairing s K a hbc
      _ = ∫ z : X × Z, ⟪s.toFun z.1, a⟫ * b z.2 ∂(P ⊗ₘ L) := by
        have hm := integral_map hj.measurable.aemeasurable (hj.map_eq.symm ▸ hji.aestronglyMeasurable)
        rw [hj.map_eq] at hm
        exact hm.symm
      _ = _ := (kernelScore_pairing s L a hbL).symm
  exact he.symm.trans ht

end FormalDP
end

end
