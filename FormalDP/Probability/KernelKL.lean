import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.Kernel.Composition.RadonNikodym
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous

/-!
# KL of kernels under a common input distribution

The second marginal can only lose information. The conditional KL is
jointly integrated even when some conditional laws are singular.
-/

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace FormalDP.KernelKL

noncomputable section

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace.CountableOrCountablyGenerated X Y]
    (μ : Measure X) [IsFiniteMeasure μ] (K L : Kernel X Y)
    [IsFiniteKernel K] [IsFiniteKernel L]

private def klDensity (z : X × Y) : ℝ≥0∞ :=
  ENNReal.ofReal (klFun (K.rnDeriv L z.1 z.2).toReal)

omit [IsFiniteKernel K] [IsFiniteKernel L] in
private theorem klDensity_measurable : Measurable (klDensity K L) :=
  (measurable_klFun.comp (K.measurable_rnDeriv L).ennreal_toReal).ennreal_ofReal

private theorem klDensity_lintegral {x : X} (h : K x ≪ L x) :
    ∫⁻ y, klDensity K L (x, y) ∂L x = klDiv (K x) (L x) := by
  rw [klDiv_eq_lintegral_klFun_of_ac h]
  apply lintegral_congr_ae
  filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := K) (η := L) (a := x)] with y hy
  simp only [klDensity, hy]

theorem measurable_kernelKL : Measurable (fun x => klDiv (K x) (L x)) := by
  classical
  let S := {x | K x ≪ L x}
  have hS : MeasurableSet S := K.measurableSet_absolutelyContinuous L
  have hm := (klDensity_measurable K L).lintegral_kernel_prod_right' (κ := L)
  convert hm.piecewise hS (measurable_const (a := (∞ : ℝ≥0∞))) using 1
  funext x
  by_cases hx : x ∈ S
  · rw [Set.piecewise_eq_of_mem _ _ _ hx]
    exact (klDensity_lintegral K L hx).symm
  · rw [Set.piecewise_eq_of_notMem _ _ _ hx]
    exact klDiv_of_not_ac hx

/-- KL chain rule for two joint experiments with the same first marginal. -/
theorem klDiv_common_input :
    klDiv (μ ⊗ₘ K) (μ ⊗ₘ L) = ∫⁻ x, klDiv (K x) (L x) ∂μ := by
  by_cases h : μ ⊗ₘ K ≪ μ ⊗ₘ L
  · rw [klDiv_eq_lintegral_klFun_of_ac h]
    trans ∫⁻ z, klDensity K L z ∂(μ ⊗ₘ L)
    · apply lintegral_congr_ae
      filter_upwards [rnDeriv_measure_compProd_right μ K L] with z hz
      simp only [klDensity, hz]
    · rw [Measure.lintegral_compProd (klDensity_measurable K L)]
      apply lintegral_congr_ae
      exact (Measure.absolutelyContinuous_compProd_right_iff.mp h).mono
        fun _ hx => klDensity_lintegral K L hx
  · rw [klDiv_of_not_ac h]
    symm
    by_contra hf
    exact h (Measure.absolutelyContinuous_compProd_right_iff.mpr
      ((ae_lt_top (measurable_kernelKL K L) hf).mono fun _ hx => (klDiv_ne_top_iff.mp hx.ne).1))

/-- Joint convexity for arbitrary mixtures of finite kernels. -/
theorem klDiv_bind_le :
    klDiv (μ.bind K) (μ.bind L) ≤ ∫⁻ x, klDiv (K x) (L x) ∂μ := by
  rw [← klDiv_common_input]
  have h := klDiv_map_le (μ ⊗ₘ K) (μ ⊗ₘ L) measurable_snd
  change klDiv (μ ⊗ₘ K).snd (μ ⊗ₘ L).snd ≤ _ at h
  rwa [Measure.snd_compProd, Measure.snd_compProd] at h

/-- The mutual information of a parameter and an output of its conditional
channel. The product uses the actual unconditional output law. -/
def channelInfo (π : Measure X) (P : Kernel X Y) : ℝ≥0∞ :=
  klDiv (π ⊗ₘ P) (π.prod (π.bind P))

variable (π : Measure X) [IsProbabilityMeasure π] (P : Kernel X Y) [IsMarkovKernel P]

theorem channelInfo_eq :
    channelInfo π P = ∫⁻ u, klDiv (P u) (π.bind P) ∂π := by
  have h := klDiv_common_input π P (Kernel.const X (π.bind P))
  rwa [Measure.compProd_const] at h

theorem klDiv_marginal_le (ν : Measure Y) [IsFiniteMeasure ν] :
    klDiv ν (π.bind P) ≤ ∫⁻ v, klDiv ν (P v) ∂π := by
  have h := klDiv_bind_le π (Kernel.const X ν) P
  change klDiv (π.bind (fun _ => ν)) (π.bind P) ≤ ∫⁻ v, klDiv ν (P v) ∂π at h
  rwa [Measure.bind_const, measure_univ, one_smul] at h

/-- The comparison uses independent draws of the parameter. -/
theorem channelInfo_le_pair :
    channelInfo π P ≤ ∫⁻ u, ∫⁻ v, klDiv (P u) (P v) ∂π ∂π := by
  rw [channelInfo_eq]
  exact lintegral_mono fun u => klDiv_marginal_le π P (P u)

theorem channelInfo_le_const {c : ℝ≥0∞} (h : ∀ u v, klDiv (P u) (P v) ≤ c) :
    channelInfo π P ≤ c :=
  (channelInfo_le_pair π P).trans ((lintegral_mono fun u => lintegral_mono
    fun v => h u v).trans_eq (by simp))

theorem channelInfo_le_independent (P : Kernel X Y) [IsMarkovKernel P] :
    channelInfo π P ≤ ∫⁻ z, klDiv (P z.1) (P z.2) ∂(π.prod π) := by
  have hm : Measurable (fun z : X × X => klDiv (P z.1) (P z.2)) :=
    measurable_kernelKL (P.comap Prod.fst measurable_fst) (P.comap Prod.snd measurable_snd)
  rw [lintegral_prod _ hm.aemeasurable]
  exact channelInfo_le_pair π P

end

section Coupling
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (K : Kernel X Y) [IsMarkovKernel K]
    [MeasurableSpace.CountableOrCountablyGenerated (X × X) Y]
    {μ ν : Measure X} [IsProbabilityMeasure μ] {γ : Measure (X × X)}

/-- Data processing under any coupling of the two input distributions. -/
theorem klDiv_coupled_le (h₁ : γ.fst = μ) (h₂ : γ.snd = ν) :
    klDiv (μ.bind K) (ν.bind K) ≤ ∫⁻ z, klDiv (K z.1) (K z.2) ∂γ := by
  have : IsProbabilityMeasure γ := by
    rw [isProbabilityMeasure_iff, ← Set.preimage_univ (f := (Prod.fst : X × X → X)),
      ← Measure.fst_apply MeasurableSet.univ, h₁, measure_univ]
  rw [← h₁, ← h₂, Measure.fst, Measure.snd, Measure.bind_map measurable_fst.aemeasurable
    K.aemeasurable, Measure.bind_map measurable_snd.aemeasurable K.aemeasurable]
  exact klDiv_bind_le γ (K.comap Prod.fst measurable_fst) (K.comap Prod.snd measurable_snd)

end Coupling
end FormalDP.KernelKL
