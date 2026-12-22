import FormalDP.Probability.IID
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Couplings with an expected cost

A coupling is stored on the pair of observation spaces. Measurable
realizations on a shared probability space suffice to construct one.
Independent couplings add their costs on a finite product.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {P Q : Measure X} {c : X → X → ℝ}
    {b d : ℝ}

def HasCostCoupling (P Q : Measure X) (c : X → X → ℝ) (b : ℝ) : Prop :=
  ∃ R : Measure (X × X), IsProbabilityMeasure R ∧
    R.map Prod.fst = P ∧ R.map Prod.snd = Q ∧
    Integrable (Function.uncurry c) R ∧ (∫ z, c z.1 z.2 ∂R) ≤ b

open Classical in
def mismatch (x y : X) : ℝ := if x = y then 0 else 1

omit [MeasurableSpace X] in
theorem mismatch_nonneg (x y : X) : 0 ≤ mismatch x y := by unfold mismatch; split <;> norm_num

theorem measurable_mismatch [MeasurableEq X] :
    Measurable (Function.uncurry (mismatch (X := X))) :=
  Measurable.ite (measurableSet_eq_fun measurable_fst measurable_snd)
    measurable_const measurable_const

namespace HasCostCoupling
theorem of_maps {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f g : Ω → X} (hf : MeasurePreserving f μ P) (hg : MeasurePreserving g μ Q)
    (hc : Measurable (Function.uncurry c))
    (hi : Integrable (fun z => c (f z) (g z)) μ) (he : (∫ z, c (f z) (g z) ∂μ) ≤ b) :
    HasCostCoupling P Q c b := by
  let h := fun z => (f z,g z)
  have hh : Measurable h := hf.measurable.prodMk hg.measurable
  refine ⟨μ.map h, Measure.isProbabilityMeasure_map hh.aemeasurable, ?_, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hh]
    exact hf.map_eq
  · rw [Measure.map_map measurable_snd hh]
    exact hg.map_eq
  · exact (integrable_map_measure hc.aestronglyMeasurable hh.aemeasurable).mpr hi
  · exact (integral_map hh.aemeasurable hc.aestronglyMeasurable).trans_le he

theorem of_mismatch [MeasurableEq X] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f g : Ω → X} (hf : MeasurePreserving f μ P)
    (hg : MeasurePreserving g μ Q) (he : μ.real {ω | f ω ≠ g ω} ≤ b) :
    HasCostCoupling P Q mismatch b := by
  have hm : MeasurableSet {ω | f ω ≠ g ω} := (measurableSet_eq_fun hf.measurable hg.measurable).compl
  have ha : (fun z => mismatch (f z) (g z)) = {ω | f ω ≠ g ω}.indicator (fun _ => (1:ℝ)) := by
    funext z
    by_cases hz : f z = g z <;> simp [mismatch,hz]
  apply of_maps hf hg measurable_mismatch
  · rw [ha]
    exact (integrable_const _).indicator hm
  · rw [ha,integral_indicator_const _ hm,smul_eq_mul,mul_one]
    exact he

theorem mono (h : HasCostCoupling P Q c b) (hb : b ≤ d) : HasCostCoupling P Q c d := by
  obtain ⟨R,hR,hf,hg,hi,he⟩ := h
  exact ⟨R,hR,hf,hg,hi,he.trans hb⟩

theorem scale (h : HasCostCoupling P Q c b) (hd : 0 ≤ d) :
    HasCostCoupling P Q (fun x y => d * c x y) (d*b) := by
  obtain ⟨R,hR,hf,hg,hi,he⟩ := h
  refine ⟨R,hR,hf,hg,hi.const_mul _,?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left he hd

theorem pi {ι : Type*} [Fintype ι] {U : ι → Type*} [∀ i, MeasurableSpace (U i)]
    {P Q : (i : ι) → Measure (U i)} {c : (i : ι) → U i → U i → ℝ} {r : ι → ℝ}
    (hc : ∀ i, Measurable (Function.uncurry (c i)))
    (h : ∀ i, HasCostCoupling (P i) (Q i) (c i) (r i)) :
    HasCostCoupling (Measure.pi P) (Measure.pi Q)
      (fun x y => ∑ i, c i (x i) (y i)) (∑ i, r i) := by
  choose R hR hf hg hi he using h
  letI : ∀ i, IsProbabilityMeasure (R i) := hR
  have ha : MeasurePreserving (fun z i => (z i).1) (Measure.pi R) (Measure.pi P) := by
    refine ⟨measurable_pi_lambda _ fun i => (measurable_pi_apply i).fst,?_⟩
    rw [Measure.pi_map_pi (μ := R) (f := fun _ => Prod.fst) (fun _ => measurable_fst.aemeasurable)]
    exact congrArg Measure.pi (funext hf)
  have hb : MeasurePreserving (fun z i => (z i).2) (Measure.pi R) (Measure.pi Q) := by
    refine ⟨measurable_pi_lambda _ fun i => (measurable_pi_apply i).snd,?_⟩
    rw [Measure.pi_map_pi (μ := R) (f := fun _ => Prod.snd) (fun _ => measurable_snd.aemeasurable)]
    exact congrArg Measure.pi (funext hg)
  have hd : Measurable (Function.uncurry (fun x y : ∀ i, U i => ∑ i, c i (x i) (y i))) := by
    refine Finset.measurable_fun_sum _ fun i _ => ?_
    exact (hc i).comp (((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd))
  have hi' (i : ι) : Integrable (fun z : ∀ i, U i × U i => c i (z i).1 (z i).2) (Measure.pi R) :=
    ((measurePreserving_eval R i).integrable_comp (hi i).1).mpr (hi i)
  apply of_maps ha hb hd (integrable_finsetSum _ fun i _ => hi' i)
  rw [integral_finsetSum _ fun i _ => hi' i]
  refine Finset.sum_le_sum fun i _ => le_trans ?_ (he i)
  have ht := integral_map (μ := Measure.pi R) (measurePreserving_eval R i).measurable.aemeasurable
    (hc i).aestronglyMeasurable
  rw [(measurePreserving_eval R i).map_eq] at ht
  exact ht.symm.le

theorem iid (h : HasCostCoupling P Q c b) (hc : Measurable (Function.uncurry c)) (n : ℕ) :
    HasCostCoupling (iidLaw P n) (iidLaw Q n) (fun x y => ∑ j, c (x j) (y j)) (n*b) := by
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,iidLaw] using
    pi (fun _ : Fin n => hc) (fun _ => h)

end HasCostCoupling
end FormalDP
end
