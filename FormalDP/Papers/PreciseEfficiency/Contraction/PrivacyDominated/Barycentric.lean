import FormalDP.Statistics.Scores.Transport.RecordOperator
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import FormalDP.Statistics.Scores.Basic
import FormalDP.Privacy.PrivacyLoss
import FormalDP.Probability.ConditionalRoot
import FormalDP.Privacy.Composition
import FormalDP.Privacy.MixtureDensity.Density
import FormalDP.Privacy.MixtureDensity.Moments
import FormalDP.Probability.IID

/-!
# Papers / PreciseEfficiency / Contraction / PrivacyDominated / Barycentric

Density bounds relative to a mixture control the energy of a channel with one record fixed.
-/

section

/-! Family-independent scalar remainder for the barycentric bound. -/
noncomputable section
open Filter
open scoped Topology
namespace FormalDP

/-- A remainder depending only on the privacy budget. Its value at zero is immaterial
for the right-sided small-budget limit. -/
def barycentricRemainder (ρ : ℝ) : ℝ :=
  (Real.exp (2 * ρ) - 1) / (2 * ρ) - 1 +
    ((Real.exp 72 + Real.exp 20) / 2) * Real.sqrt ρ

/-- The common remainder tends to zero as the positive privacy budget vanishes. -/
theorem barycentricRemainder_tendsto :
    Tendsto barycentricRemainder (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hd : HasDerivAt (fun x : ℝ => Real.exp (2 * x)) 2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).exp
  have he : Tendsto (fun x : ℝ => (Real.exp (2 * x) - 1) / x)
      (𝓝[>] 0) (𝓝 2) := by
    simpa only [slope, vsub_eq_sub, smul_eq_mul, sub_zero, zero_add, mul_zero, zero_mul, Real.exp_zero,
      div_eq_mul_inv, mul_comm] using hd.tendsto_slope_zero_right
  have hs : Tendsto (fun x : ℝ => Real.sqrt x) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have ht := ((he.div_const 2).sub_const 1).add
    (hs.const_mul ((Real.exp 72 + Real.exp 20) / 2))
  convert ht using 1
  · funext x
    simp only [barycentricRemainder]
    congr 2
    ring
  · norm_num

/-- Exact algebraic factorization of the proved finite-budget bound. -/
theorem barycentric_bound_factorization {ρ : ℝ} (hρ : 0 < ρ) :
    Real.exp (2 * ρ) - 1 + (Real.exp 72 + Real.exp 20) * ρ * Real.sqrt ρ =
      2 * ρ * (1 + barycentricRemainder ρ) := by
  unfold barycentricRemainder
  field_simp
  ring

end FormalDP
end

end

section

/-! Component L² densities against a barycenter, with the sharp second moment bound. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace FormalDP
variable {T Y : Type*} [MeasurableSpace T] [MeasurableSpace Y]

/-- Mixing a constant probability kernel returns its fixed law. -/
theorem constantKernel_mixture (P : Measure Y) (π : Measure T) [IsProbabilityMeasure π] :
    Kernel.const T P ∘ₘ π = P := by
  ext A hA
  rw [Measure.bind_apply hA (Kernel.aemeasurable _)]
  simp

/-- A uniform ordered pair bound also bounds a component against the barycenter. -/
theorem renyiDivergence_component_mixture_le
    [MeasurableSpace.CountableOrCountablyGenerated T Y]
    (K : Kernel T Y) [IsMarkovKernel K] (π : Measure T) [IsProbabilityMeasure π]
    (a : RenyiOrder) (c : ℝ) (s : T)
    (h : ∀ t, renyiDivergence a (K s) (K t) ≤ (c : EReal)) :
    renyiDivergence a (K s) (K ∘ₘ π) ≤ (c : EReal) := by
  have he := renyiDivergence_mixture_le a π (Kernel.const T (K s)) K c h
  rwa [constantKernel_mixture] at he

variable (P Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- A finite order-two bound gives the real density in L² and its sharp squared integral. -/
theorem likelihoodRatio_memLp_integral_sq_le {b : ℝ}
    (h : renyiDivergence renyiOrderTwo P Q ≤ (b : EReal)) :
    MemLp (likelihoodRatio P Q) 2 Q ∧
      (∫ y, likelihoodRatio P Q y ^ 2 ∂Q) ≤ Real.exp b := by
  have ha := ((renyiDivergence_le_iff_ac_integral renyiOrderTwo P Q b).mp h).1
  have hm := (renyiDivergence_le_iff_moment renyiOrderTwo P Q b).mp h
  have ht : renyiMoment renyiOrderTwo P Q ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt hm ENNReal.ofReal_lt_top)
  refine ⟨likelihoodRatio_memLp_two P Q ha ht, ?_⟩
  rw [likelihoodRatio_integral_sq P Q ha]
  have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
  norm_num [renyiOrderTwo, ENNReal.toReal_ofReal (Real.exp_pos b).le] at he
  exact he

variable {K : Kernel T Y} [IsMarkovKernel K] {Q : Measure Y} [IsProbabilityMeasure Q]

/-- Canonical L² representatives from uniform second-order Renyi control. -/
def kernelL2DensityOfRenyi {b : ℝ}
    (h : ∀ t, renyiDivergence renyiOrderTwo (K t) Q ≤ (b : EReal)) : KernelL2Density K Q where
  toFun := fun t => ((likelihoodRatio_memLp_integral_sq_le (K t) Q (h t)).1).toLp
    (likelihoodRatio (K t) Q)
  represents := fun t => ((likelihoodRatio_memLp_integral_sq_le (K t) Q (h t)).1).coeFn_toLp

/-- The Hilbert norm has the same uniform exponential second moment bound. -/
theorem kernelL2DensityOfRenyi_norm_sq_le {b : ℝ}
    (h : ∀ t, renyiDivergence renyiOrderTwo (K t) Q ≤ (b : EReal)) (t : T) :
    ‖(kernelL2DensityOfRenyi h).toFun t‖^2 ≤ Real.exp b := by
  rw [real_l2_norm_sq]
  have he : (∫ y, ((kernelL2DensityOfRenyi h).toFun t y)^2 ∂Q) =
      ∫ y, likelihoodRatio (K t) Q y ^ 2 ∂Q := by
    apply integral_congr_ae
    filter_upwards [(kernelL2DensityOfRenyi h).represents t] with y hy
    rw [hy, likelihoodRatio]
  rw [he]
  exact (likelihoodRatio_memLp_integral_sq_le (K t) Q (h t)).2

omit [IsMarkovKernel K] [IsProbabilityMeasure Q] in
/-- A uniform L² density norm bound supplies the manuscript weighted condition once
the Hilbert-valued representative is AE strongly measurable. -/
theorem KernelL2Density.weighted_moment_of_bound {μ : Measure T} [IsProbabilityMeasure μ]
    {p : ℕ} (Λ : KernelL2Density K Q) (s : Score μ p)
    (hΛ : AEStronglyMeasurable Λ.toFun μ) {C : ℝ}
    (hb : ∀ t, ‖Λ.toFun t‖^2 ≤ C) :
    Integrable (fun t => ‖Λ.toFun t‖^2 * ‖s.toFun t‖^2) μ := by
  have hm : AEStronglyMeasurable (fun t => ‖Λ.toFun t‖^2 * ‖s.toFun t‖^2) μ :=
    (hΛ.norm.pow 2).mul (s.memLp.aestronglyMeasurable.norm.pow 2)
  apply (s.memLp.norm.integrable_sq.const_mul C).mono' hm
  exact Filter.Eventually.of_forall fun t => by
    have hn : 0 ≤ ‖Λ.toFun t‖^2 * ‖s.toFun t‖^2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    simpa only [Real.norm_eq_abs, abs_of_nonneg hn] using
      mul_le_mul_of_nonneg_right (hb t) (sq_nonneg ‖s.toFun t‖)
end FormalDP
end

end

section

/-! Automatic Hilbert-valued measurability of kernel RN densities. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace FormalDP
variable {T Y : Type*} [MeasurableSpace T] [MeasurableSpace Y]
  [MeasurableSpace.CountablyGenerated Y]
  {K : Kernel T Y} [IsMarkovKernel K] {Q : Measure Y} [IsProbabilityMeasure Q]

/-- Every L² representative family of the kernel densities is strongly measurable.
Joint RN versions and separability follow from countable generation of the output space;
no choice of representatives or further measurability hypothesis is needed. -/
theorem KernelL2Density.stronglyMeasurable (Λ : KernelL2Density K Q) :
    StronglyMeasurable Λ.toFun := by
  apply l2Family_stronglyMeasurable Λ.toFun
    (fun t y => (mixtureComponentDensity K Q t y).toReal)
    (mixtureComponentDensity_measurable K Q).ennreal_toReal
  intro t
  filter_upwards [Λ.represents t, mixtureComponentDensity_eq_rnDeriv K Q t] with y hy hz
  simpa only [likelihoodRatio, hz] using hy
end FormalDP
end

end

section

/-! Product error bound for arbitrary supplied joint density versions. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace FormalDP
/-- Weighted quadratic control of an integrable product. -/
theorem integral_product_le_weighted_sq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (d : ℝ) :
    2 * d * (∫ x, f x * g x ∂μ) ≤
      (∫ x, (f x)^2 ∂μ) + d^2 * (∫ x, (g x)^2 ∂μ) := by
  have hi := integrable_product_of_memLp_two hf hg
  have hfi := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf
  have hgi := (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mp hg
  have hb := integral_mono (hi.const_mul (2 * d)) (hfi.add (hgi.const_mul (d^2)))
    (fun x => show 2 * d * (f x * g x) ≤ (f x)^2 + d^2 * (g x)^2 by
      nlinarith [sq_nonneg (f x - d * g x)])
  change (∫ x, 2 * d * (f x * g x) ∂μ) ≤
    (∫ x, (f x)^2 + d^2 * (g x)^2 ∂μ) at hb
  simpa only [integral_add hfi (hgi.const_mul (d^2)), integral_const_mul] using hb

namespace JointDensity
variable {T X : Type*} [MeasurableSpace T] [MeasurableSpace X]
  {K : Kernel T X} [IsMarkovKernel K] {P : Measure X} [IsProbabilityMeasure P]
  (D : JointDensity K P) (π : Measure T) [IsProbabilityMeasure π]

/-- The numerator and denominator moment bounds give a uniform error of order ρ^(3/2).
The constant is independent of both the kernel family and the mixing probability. -/
theorem product_error {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hPQ : ∀ t (a : RenyiOrder), renyiDivergence a (K t) P ≤ ((a : ℝ) * ρ : ℝ))
    (hQP : ∀ t (a : RenyiOrder), renyiDivergence a P (K t) ≤ ((a : ℝ) * ρ : ℝ))
    (t : T) :
    Integrable (fun x => (likelihoodRatio (K t) P x - 1)^2 *
      max ((D.mixture π x).toReal⁻¹ - 1) 0) P ∧
    (∫ x, (likelihoodRatio (K t) P x - 1)^2 *
      max ((D.mixture π x).toReal⁻¹ - 1) 0 ∂P) ≤
      (Real.exp 72 + Real.exp 20) * ρ * Real.sqrt ρ := by
  let f : X → ℝ := fun x => (likelihoodRatio (K t) P x - 1)^2
  let g : X → ℝ := fun x => max ((D.mixture π x).toReal⁻¹ - 1) 0
  have hf : MemLp f 2 P := likelihoodRatio_difference_sq_memLp
    (K t) P hρ hρ1 (hPQ t) (hQP t)
  have hg0 := D.reciprocal_second_moment π hρ hρ1 hPQ hQP
  have hg : MemLp g 2 P := (memLp_two_iff_integrable_sq
    ((((D.mixture_measurable π).ennreal_toReal.inv.sub_const 1).max
      measurable_const).aestronglyMeasurable)).mpr hg0.1
  refine ⟨integrable_product_of_memLp_two hf hg, ?_⟩
  have hf0 : (∫ x, (f x)^2 ∂P) ≤ 2 * Real.exp 72 * ρ^2 := by
    have he := (likelihoodRatio_difference_fourth (K t) P hρ hρ1 (hPQ t) (hQP t)).2
    simpa only [f, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs] using he
  have hd := Real.sqrt_pos.mpr hρ
  have hds := Real.sq_sqrt hρ.le
  have hb := integral_product_le_weighted_sq hf hg (Real.sqrt ρ)
  rw [hds] at hb
  have hc := mul_le_mul_of_nonneg_left hg0.2 hρ.le
  change (∫ x, f x * g x ∂P) ≤ _
  change ρ * (∫ x, (g x)^2 ∂P) ≤ _ at hc
  apply (mul_le_mul_iff_right₀ (show 0 < 2 * Real.sqrt ρ by positivity)).mp
  have he : 2 * Real.sqrt ρ * ((Real.exp 72 + Real.exp 20) * ρ * Real.sqrt ρ) =
      2 * (Real.exp 72 + Real.exp 20) * ρ^2 := by
    calc
      _ = 2 * (Real.exp 72 + Real.exp 20) * ρ * (Real.sqrt ρ)^2 := by ring
      _ = _ := by rw [hds]; ring
  rw [he]
  nlinarith
end JointDensity
end FormalDP
end

end

section

/-! Barycentric energy bounds from the manuscript's supplied joint density hypothesis. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace FormalDP
variable {T X : Type*} [MeasurableSpace T] [MeasurableSpace X]

namespace JointDensity
variable {K : Kernel T X} [IsMarkovKernel K] {P : Measure X} [IsProbabilityMeasure P]
  (D : JointDensity K P) (π : Measure T) [IsProbabilityMeasure π]

/-- The denominator-weighted pairwise energy is integrable and uniformly bounded. -/
theorem quotient_energy_bound {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hPQ : ∀ t (a : RenyiOrder), renyiDivergence a (K t) P ≤ ((a : ℝ) * ρ : ℝ))
    (hQP : ∀ t (a : RenyiOrder), renyiDivergence a P (K t) ≤ ((a : ℝ) * ρ : ℝ))
    (t : T) :
    Integrable (fun x => (likelihoodRatio (K t) P x - 1)^2 /
      (D.mixture π x).toReal) P ∧
    (∫ x, (likelihoodRatio (K t) P x - 1)^2 /
      (D.mixture π x).toReal ∂P) ≤
      Real.exp (2 * ρ) - 1 + (Real.exp 72 + Real.exp 20) * ρ * Real.sqrt ρ := by
  let f : X → ℝ := fun x => (likelihoodRatio (K t) P x - 1)^2
  let z : X → ℝ := fun x => (D.mixture π x).toReal
  have hf : Integrable f P := by
    have hi := (likelihoodRatio_difference_power (K t) P hρ hρ1
      (hPQ t) (hQP t) 2 (by norm_num)).1
    simpa only [f, sq_abs] using hi
  have he := D.product_error π hρ hρ1 hPQ hQP t
  have hi : Integrable (fun x => f x + f x * max ((z x)⁻¹ - 1) 0) P := hf.add he.1
  have hb : ∀ x, f x / z x ≤ f x + f x * max ((z x)⁻¹ - 1) 0 := by
    intro x
    have hmax := le_max_left ((z x)⁻¹ - 1) 0
    have hn : 0 ≤ f x := sq_nonneg _
    rw [div_eq_mul_inv]
    nlinarith [mul_le_mul_of_nonneg_left hmax hn]
  have hq : Integrable (fun x => f x / z x) P := by
    apply hi.mono'
      (((Measure.measurable_rnDeriv (K t) P).ennreal_toReal.sub_const 1).pow_const 2 |>.div
        (D.mixture_measurable π).ennreal_toReal).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by
      have hn : 0 ≤ f x / z x := div_nonneg (sq_nonneg _) ENNReal.toReal_nonneg
      change ‖f x / z x‖ ≤ _
      simpa only [Real.norm_eq_abs, abs_of_nonneg hn] using hb x
  refine ⟨hq, ?_⟩
  have hle := integral_mono hq hi hb
  rw [integral_add hf he.1] at hle
  have hc := chiSquare_le_of_renyi_two (K t) P (hPQ t renyiOrderTwo)
  exact hle.trans (add_le_add hc he.2)

end JointDensity

variable (K : Kernel T X) [IsMarkovKernel K] (π : Measure T) [IsProbabilityMeasure π]
  (D : ∀ s, JointDensity K (K s))

/-- Explicit uniform barycentric energy bound for supplied joint RN versions,
without a countable-generation hypothesis on the output space. -/
theorem barycentric_energy_bound_joint (D : ∀ s, JointDensity K (K s)) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (h : ∀ s t (a : RenyiOrder), renyiDivergence a (K s) (K t) ≤ ((a : ℝ) * ρ : ℝ))
    (s t : T) :
    Integrable (fun x => (likelihoodRatio (K t) (K ∘ₘ π) x -
      likelihoodRatio (K s) (K ∘ₘ π) x)^2) (K ∘ₘ π) ∧
    (∫ x, (likelihoodRatio (K t) (K ∘ₘ π) x -
      likelihoodRatio (K s) (K ∘ₘ π) x)^2 ∂(K ∘ₘ π)) ≤
      Real.exp (2 * ρ) - 1 + (Real.exp 72 + Real.exp 20) * ρ * Real.sqrt ρ := by
  have hac : ∀ u v, K u ≪ K v := fun u v =>
    ((renyiDivergence_le_iff_ac_integral renyiOrderTwo (K u) (K v) (2 * ρ)).mp
      (h u v renyiOrderTwo)).1
  have he := (D s).quotient_energy_bound π hρ hρ1 (fun t => h t s) (h s) t
  have hd := (D s).mixture_eq_rnDeriv π (fun u => hac u s)
  have heq : (fun x => (likelihoodRatio (K t) (K s) x - 1)^2 /
      ((D s).mixture π x).toReal) =ᵐ[K s]
      (fun x => (likelihoodRatio (K t) (K s) x - 1)^2 /
        likelihoodRatio (K ∘ₘ π) (K s) x) := by
    filter_upwards [hd] with x hx
    simp only [likelihoodRatio, hx]
  have ht := component_mixture_equivalent K π hac t
  have hs := component_mixture_equivalent K π hac s
  refine ⟨(likelihoodRatio_reference_energy_integrable_iff (K t) (K s) (K ∘ₘ π)
    ht.1 hs.1 hs.2).mpr (he.1.congr heq), ?_⟩
  rw [mixture_reference_energy_integral K π hac s t, ← integral_congr_ae heq]
  exact he.2

end FormalDP
end

end

section

/-! Uniform product error in the denominator estimate for `lem:barycentric`. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace FormalDP

variable {T X : Type*} [MeasurableSpace T] [MeasurableSpace X]
  [MeasurableSpace.CountablyGenerated X] (K : Kernel T X) [IsMarkovKernel K]
  (π : Measure T) [IsProbabilityMeasure π]

/-- The numerator and denominator moment bounds give a uniform error of order ρ^(3/2).
The constant is independent of both the kernel family and the mixing probability. -/
theorem mixture_product_error {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (h : ∀ s t (a : RenyiOrder), renyiDivergence a (K s) (K t) ≤ ((a : ℝ) * ρ : ℝ))
    (s t : T) :
    Integrable (fun x => (likelihoodRatio (K t) (K s) x - 1)^2 *
      max ((mixtureDensity K (K s) π x).toReal⁻¹ - 1) 0) (K s) ∧
    (∫ x, (likelihoodRatio (K t) (K s) x - 1)^2 *
      max ((mixtureDensity K (K s) π x).toReal⁻¹ - 1) 0 ∂K s) ≤
      (Real.exp 72 + Real.exp 20) * ρ * Real.sqrt ρ :=
  (jointDensityOfKernel K (K s)).product_error π hρ hρ1 (fun t => h t s) (h s) t
end FormalDP
end

end

section

/-! Explicit finite-budget squared barycentric distance bound for `lem:barycentric`. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace FormalDP
variable {T X : Type*} [MeasurableSpace T] [MeasurableSpace X]
  [MeasurableSpace.CountablyGenerated X] (K : Kernel T X) [IsMarkovKernel K]
  (π : Measure T) [IsProbabilityMeasure π]

/-- The denominator-weighted pairwise energy is integrable and uniformly bounded. -/
theorem mixture_quotient_energy_bound {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (h : ∀ s t (a : RenyiOrder), renyiDivergence a (K s) (K t) ≤ ((a : ℝ) * ρ : ℝ))
    (s t : T) :
    Integrable (fun x => (likelihoodRatio (K t) (K s) x - 1)^2 /
      (mixtureDensity K (K s) π x).toReal) (K s) ∧
    (∫ x, (likelihoodRatio (K t) (K s) x - 1)^2 /
      (mixtureDensity K (K s) π x).toReal ∂K s) ≤
      Real.exp (2 * ρ) - 1 + (Real.exp 72 + Real.exp 20) * ρ * Real.sqrt ρ :=
  (jointDensityOfKernel K (K s)).quotient_energy_bound π hρ hρ1 (fun t => h t s) (h s) t

/-- Explicit uniform barycentric energy bound under the automatic jointly measurable RN
construction. No moment assumptions are added to the pairwise Renyi hypothesis. -/
theorem barycentric_energy_bound {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (h : ∀ s t (a : RenyiOrder), renyiDivergence a (K s) (K t) ≤ ((a : ℝ) * ρ : ℝ))
    (s t : T) :
    Integrable (fun x => (likelihoodRatio (K t) (K ∘ₘ π) x -
      likelihoodRatio (K s) (K ∘ₘ π) x)^2) (K ∘ₘ π) ∧
    (∫ x, (likelihoodRatio (K t) (K ∘ₘ π) x -
      likelihoodRatio (K s) (K ∘ₘ π) x)^2 ∂(K ∘ₘ π)) ≤
      Real.exp (2 * ρ) - 1 + (Real.exp 72 + Real.exp 20) * ρ * Real.sqrt ρ :=
  barycentric_energy_bound_joint K π (fun s => jointDensityOfKernel K (K s)) hρ hρ1 h s t

/-- The actual difference of likelihood ratios under the barycenter belongs to L². -/
theorem barycentric_difference_memLp {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (h : ∀ s t (a : RenyiOrder), renyiDivergence a (K s) (K t) ≤ ((a : ℝ) * ρ : ℝ))
    (s t : T) :
    MemLp (fun x => likelihoodRatio (K t) (K ∘ₘ π) x -
      likelihoodRatio (K s) (K ∘ₘ π) x) 2 (K ∘ₘ π) := by
  exact (memLp_two_iff_integrable_sq
    (((Measure.measurable_rnDeriv (K t) (K ∘ₘ π)).ennreal_toReal.sub
      (Measure.measurable_rnDeriv (K s) (K ∘ₘ π)).ennreal_toReal).aestronglyMeasurable)).mpr
    (barycentric_energy_bound K π hρ hρ1 h s t).1
end FormalDP
end

end

section

/-! Uniform barycentric conclusions for supplied jointly measurable RN versions.
Manuscript: `lem:barycentric`; no countable-generation hypothesis is imposed. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace FormalDP
variable {T X : Type*} [MeasurableSpace T] [MeasurableSpace X]
  (K : Kernel T X) [IsMarkovKernel K] (π : Measure T) [IsProbabilityMeasure π]

/-- The actual barycentric likelihood difference is L² throughout the closed budget interval. -/
theorem barycentric_difference_memLp_joint (D : ∀ s, JointDensity K (K s))
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (h : ∀ s t (a : RenyiOrder), renyiDivergence a (K s) (K t) ≤ ((a : ℝ) * ρ : ℝ))
    (s t : T) :
    MemLp (fun x => likelihoodRatio (K t) (K ∘ₘ π) x -
      likelihoodRatio (K s) (K ∘ₘ π) x) 2 (K ∘ₘ π) := by
  rcases hρ.eq_or_lt with hz | hp
  · subst ρ
    apply barycentric_difference_memLp_zero K π
    intro u v
    simpa using h u v renyiOrderTwo
  · exact (memLp_two_iff_integrable_sq
      (((Measure.measurable_rnDeriv (K t) (K ∘ₘ π)).ennreal_toReal.sub
        (Measure.measurable_rnDeriv (K s) (K ∘ₘ π)).ennreal_toReal).aestronglyMeasurable)).mpr
      (barycentric_energy_bound_joint K π D hp hρ1 h s t).1

/-- The manuscript's supremum bound with a family-independent vanishing remainder,
including the zero-budget endpoint. -/
theorem barycentric_energy_sup_le_joint (D : ∀ s, JointDensity K (K s))
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (h : ∀ s t (a : RenyiOrder), renyiDivergence a (K s) (K t) ≤ ((a : ℝ) * ρ : ℝ)) :
    (⨆ st : T × T, ∫ x, (likelihoodRatio (K st.2) (K ∘ₘ π) x -
      likelihoodRatio (K st.1) (K ∘ₘ π) x)^2 ∂(K ∘ₘ π)) ≤
      2 * ρ * (1 + barycentricRemainder ρ) := by
  rcases hρ.eq_or_lt with hz | hp
  · subst ρ
    have h0 : ∀ s t, renyiDivergence renyiOrderTwo (K s) (K t) ≤ (0 : EReal) := by
      intro s t
      simpa using h s t renyiOrderTwo
    rw [barycentric_energy_sup_zero K π h0]
    simp
  · haveI : Nonempty T := nonempty_of_isProbabilityMeasure π
    apply ciSup_le
    intro st
    rw [← barycentric_bound_factorization hp]
    exact (barycentric_energy_bound_joint K π D hp hρ1 h st.1 st.2).2

/-- A common small-budget neighborhood works for every family, every supplied density
version, every mixing law and every pair. -/
theorem barycentric_energy_uniform_eventually_joint {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ρ : ℝ in 𝓝[>] 0,
      ∀ (K : Kernel T X) [IsMarkovKernel K] (π : Measure T) [IsProbabilityMeasure π]
        (_D : ∀ s, JointDensity K (K s)),
        (∀ s t (a : RenyiOrder), renyiDivergence a (K s) (K t) ≤ ((a : ℝ) * ρ : ℝ)) →
        ∀ s t, (∫ x, (likelihoodRatio (K t) (K ∘ₘ π) x -
          likelihoodRatio (K s) (K ∘ₘ π) x)^2 ∂(K ∘ₘ π)) ≤ 2 * ρ * (1 + ε) := by
  have he : ∀ᶠ ρ : ℝ in 𝓝[>] 0, barycentricRemainder ρ < ε :=
    barycentricRemainder_tendsto.eventually (eventually_lt_nhds hε)
  have hpos : ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0 < ρ := self_mem_nhdsWithin
  have hone : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ρ < 1 :=
    (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds
  filter_upwards [he, hpos, hone] with ρ he hp h1
  intro K hK π hπ D h s t
  have hb := (barycentric_energy_bound_joint K π D hp h1.le h s t).2
  rw [barycentric_bound_factorization hp] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left
    (by linarith : 1 + barycentricRemainder ρ ≤ 1 + ε) (by positivity))
end FormalDP
end

end

section

/-! A family-independent vanishing remainder for `lem:barycentric`. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace FormalDP

variable {T X : Type*} [MeasurableSpace T] [MeasurableSpace X]
  [MeasurableSpace.CountablyGenerated X] (K : Kernel T X) [IsMarkovKernel K]
  (π : Measure T) [IsProbabilityMeasure π]

/-- Uniform asymptotic-form bound, with a single explicit remainder for every family,
mixing law and pair of indices. -/
theorem barycentric_energy_asymptotic {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (h : ∀ s t (a : RenyiOrder), renyiDivergence a (K s) (K t) ≤ ((a : ℝ) * ρ : ℝ))
    (s t : T) :
    (∫ x, (likelihoodRatio (K t) (K ∘ₘ π) x -
      likelihoodRatio (K s) (K ∘ₘ π) x)^2 ∂(K ∘ₘ π)) ≤
      2 * ρ * (1 + barycentricRemainder ρ) := by
  rw [← barycentric_bound_factorization hρ]
  exact (barycentric_energy_bound K π hρ hρ1 h s t).2

/-- The supremum over all ordered pairs obeys the same common-remainder bound. -/
theorem barycentric_energy_sup_le {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (h : ∀ s t (a : RenyiOrder), renyiDivergence a (K s) (K t) ≤ ((a : ℝ) * ρ : ℝ)) :
    (⨆ st : T × T, ∫ x, (likelihoodRatio (K st.2) (K ∘ₘ π) x -
      likelihoodRatio (K st.1) (K ∘ₘ π) x)^2 ∂(K ∘ₘ π)) ≤
      2 * ρ * (1 + barycentricRemainder ρ) := by
  haveI : Nonempty T := nonempty_of_isProbabilityMeasure π
  exact ciSup_le fun st => barycentric_energy_asymptotic K π hρ hρ1 h st.1 st.2

/-- The small-budget neighborhood is chosen before the kernel and mixing law:
this records uniformity, rather than only a separate limit for each fixed family. -/
theorem barycentric_energy_uniform_eventually {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ρ : ℝ in 𝓝[>] 0,
      ∀ (K : Kernel T X) [IsMarkovKernel K] (π : Measure T) [IsProbabilityMeasure π],
        (∀ s t (a : RenyiOrder), renyiDivergence a (K s) (K t) ≤ ((a : ℝ) * ρ : ℝ)) →
        ∀ s t, (∫ x, (likelihoodRatio (K t) (K ∘ₘ π) x -
          likelihoodRatio (K s) (K ∘ₘ π) x)^2 ∂(K ∘ₘ π)) ≤ 2 * ρ * (1 + ε) := by
  have he : ∀ᶠ ρ : ℝ in 𝓝[>] 0, barycentricRemainder ρ < ε :=
    barycentricRemainder_tendsto.eventually (eventually_lt_nhds hε)
  have hpos : ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0 < ρ := self_mem_nhdsWithin
  have hone : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ρ < 1 :=
    (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds
  filter_upwards [he, hpos, hone] with ρ he hp h1
  intro K hK π hπ h s t
  exact (barycentric_energy_asymptotic K π hp h1.le h s t).trans
    (mul_le_mul_of_nonneg_left (by linarith : 1 + barycentricRemainder ρ ≤ 1 + ε)
      (by positivity))

/-- The common-remainder bound covers the closed budget interval, including zero. -/
theorem barycentric_energy_sup_le_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (h : ∀ s t (a : RenyiOrder), renyiDivergence a (K s) (K t) ≤ ((a : ℝ) * ρ : ℝ)) :
    (⨆ st : T × T, ∫ x, (likelihoodRatio (K st.2) (K ∘ₘ π) x -
      likelihoodRatio (K st.1) (K ∘ₘ π) x)^2 ∂(K ∘ₘ π)) ≤
      2 * ρ * (1 + barycentricRemainder ρ) :=
  barycentric_energy_sup_le_joint K π (fun s => jointDensityOfKernel K (K s)) hρ hρ1 h

/-- The L² conclusion likewise includes the zero-budget endpoint. -/
theorem barycentric_difference_memLp_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (h : ∀ s t (a : RenyiOrder), renyiDivergence a (K s) (K t) ≤ ((a : ℝ) * ρ : ℝ))
    (s t : T) :
    MemLp (fun x => likelihoodRatio (K t) (K ∘ₘ π) x -
      likelihoodRatio (K s) (K ∘ₘ π) x) 2 (K ∘ₘ π) :=
  barycentric_difference_memLp_joint K π (fun s => jointDensityOfKernel K (K s)) hρ hρ1 h s t

end FormalDP
end

end

section

/-! Fix one record and average the background dataset, as used before
`lem:cond-score-operator`. No conditional-probability version is assumed. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace FormalDP
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {n : ℕ}

/-- Equal replacements use nonnegative budget; distinct replacements use adjacency. -/
theorem fixedRecordKernel_renyi (M : Mechanism X Y n) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hM : IsZCDP M ρ) (i : Fin n) (a : RenyiOrder) (x y : X) (S : Dataset X n) :
    renyiDivergence a (fixedRecordKernel M i (x, S)) (fixedRecordKernel M i (y, S)) ≤
      ((a : ℝ) * ρ : ℝ) := by
  change renyiDivergence a (M.kernel (Function.update S i x))
    (M.kernel (Function.update S i y)) ≤ _
  by_cases hxy : x = y
  · rw [hxy, renyiDivergence_self]
    exact EReal.coe_nonneg.mpr (mul_nonneg (zero_le_one.trans a.property.le) hρ)
  · apply hM _ _ _ a
    refine ⟨i, ?_, ?_⟩
    · simpa using hxy
    · intro j hj
      simp only [Function.update_of_ne hj]

/-- Averaging a common background preserves the pairwise zCDP Renyi bounds. -/
theorem fixedRecordOutput_renyi
    (M : Mechanism X Y n) {ρ : ℝ} (hρ : 0 ≤ ρ) (hM : IsZCDP M ρ) (i : Fin n)
    (π : Measure (Dataset X n)) [IsProbabilityMeasure π] (a : RenyiOrder) (x y : X) :
    renyiDivergence a (fixedRecordOutput M i π x) (fixedRecordOutput M i π y) ≤
      ((a : ℝ) * ρ : ℝ) :=
  averagedKernel_renyi_le (fixedRecordKernel M i) π a ((a : ℝ) * ρ)
    (fun u v S => fixedRecordKernel_renyi M hρ hM i a u v S) x y

/-- The fixed-record output family satisfies the actual barycentric energy bound. -/
theorem fixedRecordOutput_barycentric [MeasurableSpace.CountablyGenerated Y]
    (M : Mechanism X Y n) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hM : IsZCDP M ρ)
    (i : Fin n) (π : Measure (Dataset X n)) [IsProbabilityMeasure π]
    (ν : Measure X) [IsProbabilityMeasure ν] (s t : X) :
    let K := fixedRecordOutput M i π
    Integrable (fun y => (likelihoodRatio (K t) (K ∘ₘ ν) y -
      likelihoodRatio (K s) (K ∘ₘ ν) y)^2) (K ∘ₘ ν) ∧
      (∫ y, (likelihoodRatio (K t) (K ∘ₘ ν) y -
        likelihoodRatio (K s) (K ∘ₘ ν) y)^2 ∂(K ∘ₘ ν)) ≤
        Real.exp (2 * ρ) - 1 + (Real.exp 72 + Real.exp 20) * ρ * Real.sqrt ρ := by
  exact barycentric_energy_bound (fixedRecordOutput M i π) ν hρ hρ1
    (fun s t a => fixedRecordOutput_renyi M hρ.le hM i π a s t) s t
end FormalDP
end

end

section

/-! Reconstruction of the actual iid mechanism output from fixed-record output laws.
Manuscript: the barycenter identity preceding `lem:cond-score-operator`. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace FormalDP
variable {A T Y : Type*} [MeasurableSpace A] [MeasurableSpace T] [MeasurableSpace Y]

variable {X : Type*} [MeasurableSpace X] {n : ℕ}

/-- Barycentric energy now uses the actual iid mechanism output as reference. -/
theorem fixedRecordOutput_actual_energy [MeasurableSpace.CountablyGenerated Y]
    (M : Mechanism X Y n) (P : Measure X) [IsProbabilityMeasure P]
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hM : IsZCDP M ρ) (i : Fin n) (s t : X) :
    let K := fixedRecordOutput M i (iidLaw P n)
    let Q := M.kernel ∘ₘ iidLaw P n
    Integrable (fun y => (likelihoodRatio (K t) Q y - likelihoodRatio (K s) Q y)^2) Q ∧
      (∫ y, (likelihoodRatio (K t) Q y - likelihoodRatio (K s) Q y)^2 ∂Q) ≤
        Real.exp (2 * ρ) - 1 + (Real.exp 72 + Real.exp 20) * ρ * Real.sqrt ρ := by
  have he := fixedRecordOutput_barycentric M hρ hρ1 hM i (iidLaw P n) P s t
  dsimp only at he ⊢
  rwa [fixedRecordOutput_mixture] at he
end FormalDP
end

end
