import FormalDP.Privacy.ZCDP
import Mathlib.Probability.Kernel.Composition.Prod

/-!
# Conditional Rényi composition

The kernel density argument is applied only to a real likelihood statistic.
The resulting inequalities on the output laws use arbitrary measurable spaces.
All the comparisons are one-sided, including at histories with zero mass.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP

section Countable

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace.CountableOrCountablyGenerated X Y]

/-- The conditional kernel moment equals the moment of its actual probability laws. -/
theorem kernel_likelihood_moment (a : RenyiOrder) (K L : Kernel X Y)
    [IsMarkovKernel K] [IsMarkovKernel L] (x : X) (hac : K x ≪ L x) :
    (∫⁻ y, K.rnDeriv L x y ^ (a : ℝ) ∂L x) = renyiMoment a (K x) (L x) := by
  rw [renyiMoment_of_ac a _ _ hac]
  apply lintegral_congr_ae
  filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := K) (η := L) (a := x)] with y hy
  rw [hy]

/-- A uniform moment bound, using the joint Radon–Nikodym formula. -/
theorem renyiMoment_adaptive_le (a : RenyiOrder) (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q)
    (K L : Kernel X Y) [IsMarkovKernel K] [IsMarkovKernel L] (hac : ∀ x, K x ≪ L x)
    (C : ℝ≥0∞) (hC : ∀ x, renyiMoment a (K x) (L x) ≤ C) :
    renyiMoment a (P ⊗ₘ K) (Q ⊗ₘ L) ≤ renyiMoment a P Q * C := by
  rw [renyiMoment_of_ac a _ _ (hPQ.compProd (Filter.Eventually.of_forall hac)),
    renyiMoment_of_ac a P Q hPQ]
  calc
    _ = ∫⁻ z, P.rnDeriv Q z.1 ^ (a : ℝ) * K.rnDeriv L z.1 z.2 ^ (a : ℝ) ∂(Q ⊗ₘ L) := by
      apply lintegral_congr_ae
      filter_upwards [rnDeriv_measure_compProd P Q K L] with z hz
      rw [hz, ENNReal.mul_rpow_of_nonneg _ _ (zero_le_one.trans a.property.le)]
    _ = ∫⁻ x, P.rnDeriv Q x ^ (a : ℝ) * renyiMoment a (K x) (L x) ∂Q := by
      rw [Measure.lintegral_compProd (by fun_prop)]
      apply lintegral_congr
      intro x
      dsimp only
      rw [lintegral_const_mul _ (by fun_prop), kernel_likelihood_moment a K L x (hac x)]
    _ ≤ ∫⁻ x, P.rnDeriv Q x ^ (a : ℝ) * C ∂Q :=
      lintegral_mono (fun x => mul_le_mul_right (hC x) _)
    _ = _ := lintegral_mul_const C (by fun_prop)

private theorem joint_countable (a : RenyiOrder) (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (K L : Kernel X Y) [IsMarkovKernel K] [IsMarkovKernel L]
    (b c : ℝ) (hbase : renyiDivergence a P Q ≤ (b : EReal))
    (hstage : ∀ x, renyiDivergence a (K x) (L x) ≤ (c : EReal)) :
    renyiDivergence a (P ⊗ₘ K) (Q ⊗ₘ L) ≤ ((b + c : ℝ) : EReal) := by
  have hPQ := ((renyiDivergence_le_iff_ac_integral a P Q b).mp hbase).1
  have hac x := ((renyiDivergence_le_iff_ac_integral a (K x) (L x) c).mp (hstage x)).1
  rw [renyiDivergence_le_iff_moment] at hbase ⊢
  have h := renyiMoment_adaptive_le a P Q hPQ K L hac
    (ENNReal.ofReal (Real.exp (((a : ℝ) - 1) * c)))
    (fun x => (renyiDivergence_le_iff_moment a (K x) (L x) c).mp (hstage x))
  refine h.trans ((mul_le_mul_left hbase _).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  ring

/-- Adaptive composition on almost every public history. No condition is
placed on null histories, and the bound need not be strictly positive. -/
private theorem joint_countable_ae
    (a : RenyiOrder) (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (K L : Kernel X Y) [IsMarkovKernel K] [IsMarkovKernel L]
    (b c : ℝ) (hbase : renyiDivergence a P Q ≤ (b : EReal))
    (hstage : ∀ᵐ x ∂P, renyiDivergence a (K x) (L x) ≤ (c : EReal)) :
    renyiDivergence a (P ⊗ₘ K) (Q ⊗ₘ L) ≤ ((b + c : ℝ) : EReal) := by
  classical
  obtain ⟨x,hx⟩ := hstage.exists
  have hc := (renyiDivergence_nonneg a (K x) (L x)).trans hx
  obtain ⟨N,hs,hm,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp hstage)
  let K' := Kernel.piecewise hm L K
  have hk : K' =ᵐ[P] K := by
    have hN : ∀ᵐ y ∂P, y ∉ N := by simpa [ae_iff] using hz
    filter_upwards [hN] with y hy
    simp [K', Kernel.piecewise_apply, hy]
  rw [← Measure.compProd_congr hk]
  refine joint_countable a P Q K' L b c hbase fun y => ?_
  by_cases hy : y ∈ N
  · simpa only [K', Kernel.piecewise_apply, ite_eq_left hy, renyiDivergence_self] using hc
  · simp only [K', Kernel.piecewise_apply, ite_eq_right hy]
    exact Classical.byContradiction fun h => hy (hs h)

end Countable

/-- Composition when only the last state is kept. -/
private theorem bind_countable {U V : Type*}
    [MeasurableSpace U] [MeasurableSpace V]
    [MeasurableSpace.CountableOrCountablyGenerated U V]
    (a : RenyiOrder) (P Q : Measure U) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (K L : Kernel U V) [IsMarkovKernel K] [IsMarkovKernel L]
    (b c : ℝ) (hbase : renyiDivergence a P Q ≤ (b : EReal))
    (hstage : ∀ᵐ x ∂P, renyiDivergence a (K x) (L x) ≤ (c : EReal)) :
    renyiDivergence a (P.bind K) (Q.bind L) ≤ ((b + c : ℝ) : EReal) := by
  have hp := renyiDivergence_map_le a (P ⊗ₘ K) (Q ⊗ₘ L) Prod.snd measurable_snd
  change renyiDivergence a (P ⊗ₘ K).snd (Q ⊗ₘ L).snd ≤ _ at hp
  rw [Measure.snd_compProd, Measure.snd_compProd] at hp
  exact hp.trans (joint_countable_ae a P Q K L b c hbase hstage)

/-- The likelihood statistic takes values in a countably generated
space and preserves the full divergence. Only its conditional laws
require the countably generated version of adaptive composition. -/
theorem renyiDivergence_bind_adaptive_ae_le {U V : Type*}
    [MeasurableSpace U] [MeasurableSpace V]
    (a : RenyiOrder) (P Q : Measure U) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (K L : Kernel U V) [IsMarkovKernel K] [IsMarkovKernel L]
    (b c : ℝ) (hbase : renyiDivergence a P Q ≤ (b : EReal))
    (hstage : ∀ᵐ x ∂P, renyiDivergence a (K x) (L x) ≤ (c : EReal)) :
    renyiDivergence a (P.bind K) (Q.bind L) ≤ ((b + c : ℝ) : EReal) := by
  have hac : K ∘ₘ P ≪ L ∘ₘ Q := by
    refine Measure.AbsolutelyContinuous.comp
      ((renyiDivergence_le_iff_ac_integral a P Q b).mp hbase).1 ?_
    filter_upwards [hstage] with x hx using
      ((renyiDivergence_le_iff_ac_integral a _ _ c).mp hx).1
  let f := fun y => ((K ∘ₘ P).rnDeriv (L ∘ₘ Q) y).toReal
  have hf : Measurable f := ((K ∘ₘ P).measurable_rnDeriv (L ∘ₘ Q)).ennreal_toReal
  let : IsMarkovKernel (K.map f) := Kernel.IsMarkovKernel.map _ hf
  let : IsMarkovKernel (L.map f) := Kernel.IsMarkovKernel.map _ hf
  have h : ∀ᵐ x ∂P, renyiDivergence a (K.map f x) (L.map f x) ≤ (c : EReal) := by
    filter_upwards [hstage] with x hx
    rw [Kernel.map_apply _ hf, Kernel.map_apply _ hf]
    exact (renyiDivergence_map_le a _ _ f hf).trans hx
  have hm := bind_countable a P Q _ _ b c hbase h
  change renyiDivergence a (K.map f ∘ₘ P) (L.map f ∘ₘ Q) ≤ _ at hm
  rw [← Measure.map_comp P K hf, ← Measure.map_comp Q L hf] at hm
  exact (renyiDivergence_map_likelihood a _ _ hac) ▸ hm

/-- Keeping the entire history is allowed for arbitrary measurable
spaces, even if the second release admits no countable generator. -/
theorem renyiDivergence_adaptive_ae_le {U V : Type*}
    [MeasurableSpace U] [MeasurableSpace V]
    (a : RenyiOrder) (P Q : Measure U) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (K L : Kernel U V) [IsMarkovKernel K] [IsMarkovKernel L]
    (b c : ℝ) (hbase : renyiDivergence a P Q ≤ (b : EReal))
    (hstage : ∀ᵐ x ∂P, renyiDivergence a (K x) (L x) ≤ (c : EReal)) :
    renyiDivergence a (P ⊗ₘ K) (Q ⊗ₘ L) ≤ ((b + c : ℝ) : EReal) := by
  rw [Measure.compProd_eq_comp_prod, Measure.compProd_eq_comp_prod]
  refine renyiDivergence_bind_adaptive_ae_le a _ _ _ _ b c hbase ?_
  filter_upwards [hstage] with x hx
  rw [Kernel.prod_apply, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
    Measure.dirac_prod]
  exact (renyiDivergence_map_le a _ _ _ measurable_prodMk_left).trans hx

/-- Uniform second-stage bounds imply the same comparison for the full history. -/
theorem renyiDivergence_adaptive_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (a : RenyiOrder) (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (K L : Kernel X Y) [IsMarkovKernel K] [IsMarkovKernel L]
    (b c : ℝ) (hbase : renyiDivergence a P Q ≤ (b : EReal))
    (hstage : ∀ x, renyiDivergence a (K x) (L x) ≤ (c : EReal)) :
    renyiDivergence a (P ⊗ₘ K) (Q ⊗ₘ L) ≤ ((b + c : ℝ) : EReal) :=
  renyiDivergence_adaptive_ae_le a P Q K L b c hbase (Filter.Eventually.of_forall hstage)

section Mixture
variable {T Y : Type*} [MeasurableSpace T] [MeasurableSpace Y]

/-- Only the conditional laws seen under the common mixing law matter. -/
theorem renyiDivergence_mixture_ae_le (a : RenyiOrder) (π : Measure T) [IsProbabilityMeasure π]
    (K L : Kernel T Y) [IsMarkovKernel K] [IsMarkovKernel L] (c : ℝ)
    (h : ∀ᵐ t ∂π, renyiDivergence a (K t) (L t) ≤ (c : EReal)) :
    renyiDivergence a (K ∘ₘ π) (L ∘ₘ π) ≤ (c : EReal) := by
  simpa only [zero_add] using renyiDivergence_bind_adaptive_ae_le a π π K L 0 c
    (by simp [renyiDivergence_self]) h

/-- A common random input preserves a uniform conditional bound. -/
theorem renyiDivergence_mixture_le (a : RenyiOrder) (π : Measure T) [IsProbabilityMeasure π]
    (K L : Kernel T Y) [IsMarkovKernel K] [IsMarkovKernel L] (c : ℝ)
    (h : ∀ t, renyiDivergence a (K t) (L t) ≤ (c : EReal)) :
    renyiDivergence a (K ∘ₘ π) (L ∘ₘ π) ≤ (c : EReal) :=
  renyiDivergence_mixture_ae_le a π K L c (Filter.Eventually.of_forall h)

variable {A : Type*} [MeasurableSpace A]

/-- Common-context mixing transfers a uniform ordered-pair bound to the output family. -/
theorem averagedKernel_renyi_le
    (K : Kernel (A × T) Y) [IsMarkovKernel K] (π : Measure T) [IsProbabilityMeasure π]
    (a : RenyiOrder) (c : ℝ)
    (h : ∀ u v t, renyiDivergence a (K (u, t)) (K (v, t)) ≤ (c : EReal)) (u v : A) :
    renyiDivergence a (averagedKernel K π u) (averagedKernel K π v) ≤ (c : EReal) := by
  rw [averagedKernel_apply, averagedKernel_apply]
  exact renyiDivergence_mixture_le a π _ _ c (h u v)

end Mixture
end FormalDP
end
