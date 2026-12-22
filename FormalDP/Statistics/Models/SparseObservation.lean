import FormalDP.Statistics.Models.SparseCurve
import FormalDP.Probability.CouplingCost

/-!
# Coupling a sparse curve record to pure noise

A record contains all the private locations and all responses from
one curve. Use the same locations and Gaussian errors in the two
experiments. There is only one possible replacement of the record,
even if several measurements see a nonzero signal.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
open FeatureRegression
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {m : ℕ}

namespace RandomCurve

/-- A bound for the whole record, uniform in the design distribution.
The signal events within one curve need not be independent. -/
theorem noise_coupling [StandardBorelSpace X] (P : RandomCurve μ)
    {δ : ℝ} (h : ∀ x, P.law.real {ω | (P.path ω).eval x ≠ 0} ≤ δ)
    (Q : Measure X) [IsProbabilityMeasure Q] (k : ℕ) :
    HasCostCoupling (P.independent Q k) (iidLaw (input Q 1) k) mismatch (k*δ) := by
  let R := iidLaw (input Q 1) k
  let ν := P.law.prod R
  let A (j : Fin k) := {z : P.Ω × Dataset (X × E 1) k | (P.path z.1).eval (z.2 j).1 ≠ 0}
  have ha (j : Fin k) : MeasurableSet (A j) := by
    have hm : Measurable (fun z : P.Ω × Dataset (X × E 1) k => (z.2 j).1) :=
      ((measurable_pi_apply j).comp measurable_snd).fst
    exact (measurableSet_eq_fun (P.joint.comp (measurable_fst.prodMk hm)) measurable_const).compl
  have hb (j : Fin k) : ν.real (A j) ≤ δ := by
    rw [Measure.real,show ν = _ from rfl,Measure.prod_apply_symm (ha j),
      ← integral_toReal (measurable_measure_prodMk_right (ha j)).aemeasurable
        (ae_of_all _ fun _ => measure_lt_top _ _)]
    let g (z : Dataset (X × E 1) k) := P.law ((fun ω => (ω,z)) ⁻¹' A j)
    have hg : Integrable (fun z => (g z).toReal) R :=
      Integrable.of_bound (measurable_measure_prodMk_right (ha j)).ennreal_toReal.aestronglyMeasurable
        1 (ae_of_all _ fun z => by
          rw [Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
          exact measureReal_le_one)
    exact (integral_mono hg (integrable_const δ) (fun z => h (z j).1)).trans_eq (by simp)
  have he : {z | P.privateRead k z ≠ z.2} ⊆ ⋃ j, A j := by
    intro z hz
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hz
    apply Set.mem_iUnion.mpr
    refine ⟨j,fun hh => hj ?_⟩
    change (P.path z.1).eval (z.2 j).1 = 0 at hh
    simp [privateRead,observe,hh,response]
  refine HasCostCoupling.of_mismatch (μ := ν) (f := P.privateRead k)
    ⟨P.privateRead_measurable k,rfl⟩ measurePreserving_snd ?_
  refine (measureReal_mono he).trans ((measureReal_iUnion_fintype_le A).trans ?_)
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hb j)

end RandomCurve

namespace SparseCurve
variable (f : RegressionFunction μ) {c : X → Fin m} (hc : Measurable c) [NeZero m]

theorem support (x : X) :
    (law f hc).law.real {ω | ((law f hc).path ω).eval x ≠ 0} ≤ (m : ℝ)⁻¹ := by
  have he : {ω | (path f hc ω).eval x ≠ 0} ⊆ {c x} := by
    intro i hi
    by_contra hn
    exact hi (by simp [path,Ne.symm (show i ≠ c x from hn)])
  apply le_trans (measureReal_mono (μ := uniform m) he)
  rw [Measure.real,mass,ENNReal.toReal_inv,ENNReal.toReal_natCast]

theorem observation [StandardBorelSpace X] (Q : Measure X) [IsProbabilityMeasure Q] (k : ℕ) :
    HasCostCoupling ((law f hc).independent Q k) (iidLaw (input Q 1) k)
      mismatch ((k:ℝ) / m) := by
  rw [div_eq_mul_inv]
  exact (law f hc).noise_coupling (support f hc) Q k

end SparseCurve
end FormalDP
end
