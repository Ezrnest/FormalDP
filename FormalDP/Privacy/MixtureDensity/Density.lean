import FormalDP.Privacy.ZCDP
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.MeasureTheory.Integral.Prod
import FormalDP.Privacy.PrivacyLoss
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Privacy / MixtureDensity / Density

Mixture references give common density versions and integrable exponential bounds.
-/

section

/-! Equivalence with a mixture reference for `lem:barycentric`.
No countability or positive atom assumption is imposed on the mixing law. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace FormalDP
variable {T X : Type*} [MeasurableSpace T] [MeasurableSpace X]
  (K : Kernel T X) (π : Measure T)

/-- A measurable event is mixture-null precisely when almost all components vanish on it. -/
theorem mixture_null_iff {s : Set X} (hs : MeasurableSet s) :
    (K ∘ₘ π) s = 0 ↔ ∀ᵐ t ∂π, K t s = 0 := by
  rw [Measure.bind_apply hs K.aemeasurable, lintegral_eq_zero_iff (K.measurable_coe hs)]
  rfl

/-- A common dominating law also dominates any mixture. -/
theorem mixture_absolutelyContinuous {P : Measure X} (h : ∀ t, K t ≪ P) :
    K ∘ₘ π ≪ P := by
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hz
  exact (mixture_null_iff K π hs).mpr (Filter.Eventually.of_forall fun t => h t hz)

variable [IsProbabilityMeasure π]

/-- Pairwise absolute continuity makes every component dominated by the mixture,
including indices of zero mixing probability. -/
theorem component_absolutelyContinuous_mixture (h : ∀ s t, K s ≪ K t) (s : T) :
    K s ≪ K ∘ₘ π := by
  apply Measure.AbsolutelyContinuous.mk
  intro A hA hz
  obtain ⟨t, ht⟩ := ((mixture_null_iff K π hA).mp hz).exists
  exact h s t ht

/-- Pairwise equivalent components and their mixture have the same null events. -/
theorem component_mixture_equivalent (h : ∀ s t, K s ≪ K t) (s : T) :
    K s ≪ K ∘ₘ π ∧ K ∘ₘ π ≪ K s :=
  ⟨component_absolutelyContinuous_mixture K π h s,
    mixture_absolutelyContinuous K π (fun t => h t s)⟩

variable [IsMarkovKernel K]

/-- Even one finite Renyi order for all ordered component pairs ensures mixture equivalence. -/
theorem component_mixture_equivalent_of_renyi (a : RenyiOrder) (b : T → T → ℝ)
    (h : ∀ s t, renyiDivergence a (K s) (K t) ≤ (b s t : EReal)) (s : T) :
    K s ≪ K ∘ₘ π ∧ K ∘ₘ π ≪ K s := by
  apply component_mixture_equivalent K π
  intro u v
  exact ((renyiDivergence_le_iff_ac_integral a (K u) (K v) (b u v)).mp (h u v)).1

/-- Every component is reconstructed by its RN density against the mixture. -/
theorem component_mixture_density_law (h : ∀ s t, K s ≪ K t) (s : T) :
    (K ∘ₘ π).withDensity ((K s).rnDeriv (K ∘ₘ π)) = K s :=
  Measure.withDensity_rnDeriv_eq _ _ (component_absolutelyContinuous_mixture K π h s)

/-- Component likelihood ratios against the mixture are finite and strictly positive a.e. -/
theorem component_mixture_density_pos_finite (h : ∀ s t, K s ≪ K t) (s : T) :
    ∀ᵐ x ∂(K ∘ₘ π), 0 < (K s).rnDeriv (K ∘ₘ π) x ∧
      (K s).rnDeriv (K ∘ₘ π) x < ⊤ := by
  have hp := Measure.rnDeriv_pos' (component_mixture_equivalent K π h s).2
  exact hp.and (Measure.rnDeriv_lt_top (K s) (K ∘ₘ π))
/-- The mixture is reconstructed by its RN density relative to any fixed component. -/
theorem mixture_component_density_law (h : ∀ s t, K s ≪ K t) (s : T) :
    (K s).withDensity ((K ∘ₘ π).rnDeriv (K s)) = K ∘ₘ π :=
  Measure.withDensity_rnDeriv_eq _ _ (component_mixture_equivalent K π h s).2

/-- The denominator density Z is positive and finite under the pairwise reference law. -/
theorem mixture_component_density_pos_finite (h : ∀ s t, K s ≪ K t) (s : T) :
    ∀ᵐ x ∂K s, 0 < (K ∘ₘ π).rnDeriv (K s) x ∧
      (K ∘ₘ π).rnDeriv (K s) x < ⊤ := by
  have hp := Measure.rnDeriv_pos' (component_mixture_equivalent K π h s).1
  exact hp.and (Measure.rnDeriv_lt_top (K ∘ₘ π) (K s))

end FormalDP
end

end

section

/-! Supplied jointly measurable RN versions for `lem:barycentric`.
No countable-generation assumption is used by this interface. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace FormalDP
variable {T X : Type*} [MeasurableSpace T] [MeasurableSpace X]

/-- Mixing any supplied joint density gives the mixture law, without a countability
assumption on the output sigma-algebra. -/
theorem withDensity_lintegral_eq_mixture (K : Kernel T X) (P : Measure X) [SFinite P]
    (π : Measure T) [SFinite π] (f : T → X → ENNReal)
    (hf : Measurable (fun z : T × X => f z.1 z.2))
    (hl : ∀ t, P.withDensity (f t) = K t) :
    P.withDensity (fun x => ∫⁻ t, f t x ∂π) = K ∘ₘ π := by
  apply Measure.ext
  intro s hs
  rw [withDensity_apply _ hs, Measure.bind_apply hs K.aemeasurable]
  rw [← lintegral_lintegral_swap (μ := π) (ν := P.restrict s) (f := f) hf.aemeasurable]
  apply lintegral_congr
  intro t
  rw [← withDensity_apply _ hs, hl t]

/-- Joint density data supplied by the manuscript hypothesis. Equality with the RN
version is required separately at every index, including indices of zero mixing mass. -/
structure JointDensity (K : Kernel T X) (P : Measure X) where
  density : T → X → ENNReal
  measurable_density : Measurable (fun z : T × X => density z.1 z.2)
  density_eq_rnDeriv : ∀ t, density t =ᵐ[P] (K t).rnDeriv P

/-- Countable discrete families admit an automatic joint RN version for arbitrary output spaces. -/
def jointDensityOfCountable [Countable T] [MeasurableSingletonClass T]
    (K : Kernel T X) (P : Measure X) : JointDensity K P where
  density t := (K t).rnDeriv P
  measurable_density := measurable_from_prod_countable_right (fun t => Measure.measurable_rnDeriv (K t) P)
  density_eq_rnDeriv _ := Filter.EventuallyEq.rfl

namespace JointDensity
variable {K : Kernel T X} {P : Measure X} (D : JointDensity K P)

/-- Every supplied density reconstructs its dominated component. -/
theorem component_law [IsFiniteMeasure P] [IsMarkovKernel K]
    (h : ∀ t, K t ≪ P) (t : T) : P.withDensity (D.density t) = K t := by
  rw [withDensity_congr_ae (D.density_eq_rnDeriv t)]
  exact Measure.withDensity_rnDeriv_eq _ _ (h t)

/-- Integrated density of a supplied joint version. -/
def mixture (π : Measure T) (x : X) : ENNReal := ∫⁻ t, D.density t x ∂π

theorem mixture_measurable (π : Measure T) [SFinite π] : Measurable (D.mixture π) :=
  D.measurable_density.lintegral_prod_left'

/-- Tonelli identifies the mixed law without any automatic RN construction. -/
theorem mixture_law [IsFiniteMeasure P] [IsMarkovKernel K]
    (π : Measure T) [SFinite π] (h : ∀ t, K t ≪ P) :
    P.withDensity (D.mixture π) = K ∘ₘ π :=
  withDensity_lintegral_eq_mixture K P π D.density D.measurable_density (D.component_law h)

/-- The integrated supplied version agrees with the RN derivative of the mixture. -/
theorem mixture_eq_rnDeriv [IsFiniteMeasure P] [IsMarkovKernel K]
    (π : Measure T) [SFinite π] (h : ∀ t, K t ≪ P) :
    D.mixture π =ᵐ[P] (K ∘ₘ π).rnDeriv P := by
  have he := Measure.rnDeriv_withDensity P (D.mixture_measurable π)
  rw [D.mixture_law π h] at he
  exact he.symm

/-- Choice of a supplied joint version does not change the mixed density a.e. -/
theorem mixture_version_independent [IsFiniteMeasure P] [IsMarkovKernel K]
    (E : JointDensity K P) (π : Measure T) [SFinite π] (h : ∀ t, K t ≪ P) :
    D.mixture π =ᵐ[P] E.mixture π :=
  (D.mixture_eq_rnDeriv π h).trans (E.mixture_eq_rnDeriv π h).symm

/-- Supplied component densities are finite and positive whenever the reference is
absolutely continuous with respect to each component. -/
theorem component_pos_finite [IsFiniteMeasure P] [IsMarkovKernel K]
    (h : ∀ t, P ≪ K t) (t : T) :
    ∀ᵐ x ∂P, 0 < D.density t x ∧ D.density t x < ⊤ := by
  filter_upwards [D.density_eq_rnDeriv t, Measure.rnDeriv_pos' (h t),
    Measure.rnDeriv_lt_top (K t) P] with x hx hp hf
  rw [hx]
  exact ⟨hp, hf⟩

/-- The denominator positivity and finiteness hold for any supplied joint version. -/
theorem mixture_pos_finite [IsFiniteMeasure P] [IsMarkovKernel K]
    (π : Measure T) [IsFiniteMeasure π] (h : ∀ t, K t ≪ P) (hP : P ≪ K ∘ₘ π) :
    ∀ᵐ x ∂P, 0 < D.mixture π x ∧ D.mixture π x < ⊤ := by
  filter_upwards [D.mixture_eq_rnDeriv π h, Measure.rnDeriv_pos' hP,
    Measure.rnDeriv_lt_top (K ∘ₘ π) P] with x hx hp hf
  rw [hx]
  exact ⟨hp, hf⟩
end JointDensity
end FormalDP
end

end

section

/-! Zero-budget endpoints for zCDP and `lem:barycentric`. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] (P Q : Measure X)
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- Even the single order-two zero bound forces the probability laws to coincide. -/
theorem measure_eq_of_renyi_two_le_zero
    (h : renyiDivergence renyiOrderTwo P Q ≤ (0 : EReal)) : P = Q := by
  have hac := ((renyiDivergence_le_iff_ac_integral renyiOrderTwo P Q 0).mp h).1
  have hm := (renyiDivergence_le_iff_moment renyiOrderTwo P Q 0).mp h
  have hfin : renyiMoment renyiOrderTwo P Q ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt hm ENNReal.ofReal_lt_top)
  have hl := (likelihoodRatio_memLp_two P Q hac hfin).sub (memLp_const (1 : ℝ))
  have hi := (memLp_two_iff_integrable_sq hl.aestronglyMeasurable).mp hl
  have hc := chiSquare_le_of_renyi_two P Q h
  simp only [Real.exp_zero, sub_self] at hc
  have hz : (∫ x, (likelihoodRatio P Q x - 1)^2 ∂Q) = 0 :=
    le_antisymm hc (integral_nonneg fun x => sq_nonneg _)
  have he := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (likelihoodRatio P Q x - 1)) hi).mp hz
  apply (Measure.rnDeriv_eq_one_iff_eq hac).mp
  filter_upwards [he, Measure.rnDeriv_lt_top P Q] with x hx htop
  have hy : likelihoodRatio P Q x = 1 := by
    change (likelihoodRatio P Q x - 1)^2 = 0 at hx
    nlinarith
  have hr := ENNReal.ofReal_toReal htop.ne
  rw [show (P.rnDeriv Q x).toReal = 1 from hy] at hr
  simpa using hr.symm

variable {A : Type*} [MeasurableSpace A] {n : ℕ}

/-- Zero-zCDP mechanisms have identical laws at every adjacent input pair. -/
theorem IsZCDP.adjacent_law_eq_zero (M : Mechanism A X n) (hM : IsZCDP M 0)
    (S T : Dataset A n) (hST : Adjacent S T) : M.kernel S = M.kernel T := by
  apply measure_eq_of_renyi_two_le_zero
  simpa using hM S T hST renyiOrderTwo

variable {T : Type*} [MeasurableSpace T] (K : Kernel T X) [IsMarkovKernel K]
  (π : Measure T) [IsProbabilityMeasure π]

/-- A pairwise zero-budget family has a constant probability law. -/
theorem kernel_law_eq_of_renyi_zero
    (h : ∀ s t, renyiDivergence renyiOrderTwo (K s) (K t) ≤ (0 : EReal)) (s t : T) :
    K s = K t := measure_eq_of_renyi_two_le_zero (K s) (K t) (h s t)

/-- Every zero-budget component equals the barycenter, including zero-weight indices. -/
theorem mixture_eq_component_of_renyi_zero
    (h : ∀ s t, renyiDivergence renyiOrderTwo (K s) (K t) ≤ (0 : EReal)) (s : T) :
    K ∘ₘ π = K s := by
  ext A hA
  rw [Measure.bind_apply hA K.aemeasurable]
  simp only [kernel_law_eq_of_renyi_zero K h _ s, lintegral_const, measure_univ, mul_one]

omit [IsProbabilityMeasure π] in
/-- The barycentric squared distance is exactly zero at zero budget. -/
theorem barycentric_energy_zero
    (h : ∀ s t, renyiDivergence renyiOrderTwo (K s) (K t) ≤ (0 : EReal)) (s t : T) :
    (∫ x, (likelihoodRatio (K t) (K ∘ₘ π) x -
      likelihoodRatio (K s) (K ∘ₘ π) x)^2 ∂(K ∘ₘ π)) = 0 := by
  rw [kernel_law_eq_of_renyi_zero K h t s]
  simp

omit [IsProbabilityMeasure π] in
/-- At zero budget the actual likelihood difference is in L², for any mixing measure. -/
theorem barycentric_difference_memLp_zero
    (h : ∀ s t, renyiDivergence renyiOrderTwo (K s) (K t) ≤ (0 : EReal)) (s t : T) :
    MemLp (fun x => likelihoodRatio (K t) (K ∘ₘ π) x -
      likelihoodRatio (K s) (K ∘ₘ π) x) 2 (K ∘ₘ π) := by
  rw [kernel_law_eq_of_renyi_zero K h t s]
  simp only [sub_self]
  exact MemLp.zero

/-- The supremum of all squared pairwise distances is zero at the endpoint. -/
theorem barycentric_energy_sup_zero
    (h : ∀ s t, renyiDivergence renyiOrderTwo (K s) (K t) ≤ (0 : EReal)) :
    (⨆ st : T × T, ∫ x, (likelihoodRatio (K st.2) (K ∘ₘ π) x -
      likelihoodRatio (K st.1) (K ∘ₘ π) x)^2 ∂(K ∘ₘ π)) = 0 := by
  haveI : Nonempty T := nonempty_of_isProbabilityMeasure π
  simp only [barycentric_energy_zero K π h, ciSup_const]
end FormalDP
end

end

section

/-! Real slices of supplied joint density versions, without countability assumptions. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace FormalDP
variable {T X : Type*} [MeasurableSpace T] [MeasurableSpace X]

/-- Finite nonnegative integrals give integrable real representatives and the exact real integral. -/
theorem finite_lintegral_toReal {π : Measure T} {f : T → ENNReal} (hf : Measurable f)
    (hfin : ∫⁻ t, f t ∂π ≠ ⊤) :
    Integrable (fun t => (f t).toReal) π ∧
      (∫ t, (f t).toReal ∂π) = (∫⁻ t, f t ∂π).toReal :=
  ⟨integrable_toReal_of_lintegral_ne_top hf.aemeasurable hfin,
    integral_toReal hf.aemeasurable (ae_lt_top hf hfin)⟩

namespace JointDensity
variable {K : Kernel T X} [IsMarkovKernel K] {P : Measure X} [IsProbabilityMeasure P]
  (D : JointDensity K P) (π : Measure T) [IsProbabilityMeasure π]

theorem real_slices (h : ∀ t, K t ≪ P) :
    ∀ᵐ x ∂P, Integrable (fun t => (D.density t x).toReal) π ∧
      (∫ t, (D.density t x).toReal ∂π) = (D.mixture π x).toReal := by
  filter_upwards [D.mixture_eq_rnDeriv π h,
    Measure.rnDeriv_lt_top (K ∘ₘ π) P] with x hx ht
  apply finite_lintegral_toReal
    (D.measurable_density.comp (measurable_id.prodMk measurable_const))
  change D.mixture π x ≠ ⊤
  rw [hx]
  exact ht.ne

theorem real_integral_eq_rnDeriv (h : ∀ t, K t ≪ P) :
    (fun x => ∫ t, (D.density t x).toReal ∂π) =ᵐ[P]
      fun x => ((K ∘ₘ π).rnDeriv P x).toReal := by
  filter_upwards [D.real_slices π h, D.mixture_eq_rnDeriv π h] with x hx he
  rw [hx.2, he]

/-- Joint measurability justifies exchanging the two almost-everywhere quantifiers. -/
theorem real_pos_slices (h : ∀ t, P ≪ K t) :
    ∀ᵐ x ∂P, ∀ᵐ t ∂π, 0 < (D.density t x).toReal := by
  apply (Measure.ae_ae_comm (μ := π) (ν := P)
    (measurableSet_lt measurable_const D.measurable_density.ennreal_toReal)).mp
  apply Filter.Eventually.of_forall
  intro t
  filter_upwards [D.component_pos_finite h t] with x hx
  exact ENNReal.toReal_pos hx.1.ne' hx.2.ne

theorem log_exp_integrable (hKP : ∀ t, K t ≪ P) (hPK : ∀ t, P ≪ K t) :
    ∀ᵐ x ∂P, Integrable (fun t => Real.exp (Real.log (D.density t x).toReal)) π := by
  filter_upwards [D.real_pos_slices π hPK, D.real_slices π hKP] with x hp hi
  apply hi.1.congr
  filter_upwards [hp] with t ht
  exact (Real.exp_log ht).symm

theorem log_exp_integral (hKP : ∀ t, K t ≪ P) (hPK : ∀ t, P ≪ K t) :
    ∀ᵐ x ∂P, (∫ t, Real.exp (Real.log (D.density t x).toReal) ∂π) =
      (D.mixture π x).toReal := by
  filter_upwards [D.real_pos_slices π hPK, D.real_slices π hKP] with x hp hi
  rw [← hi.2]
  apply integral_congr_ae
  filter_upwards [hp] with t ht
  exact Real.exp_log ht
end JointDensity
end FormalDP
end

end

section

/-! Jointly measurable component densities and their mixture integral.
Manuscript: `lem:barycentric`, the density Z against a fixed component law. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace FormalDP
variable {T X : Type*} [MeasurableSpace T] [MeasurableSpace X]


variable  [MeasurableSpace.CountablyGenerated X]
  (K : Kernel T X) [IsMarkovKernel K] (P : Measure X) [IsProbabilityMeasure P]
  (π : Measure T) [IsProbabilityMeasure π]

/-- A jointly measurable version of every component density against one fixed law. -/
def mixtureComponentDensity (t : T) (x : X) : ENNReal :=
  Kernel.rnDeriv K (Kernel.const T P) t x

omit [IsMarkovKernel K] [IsProbabilityMeasure P] in
theorem mixtureComponentDensity_measurable :
    Measurable (fun z : T × X => mixtureComponentDensity K P z.1 z.2) :=
  Kernel.measurable_rnDeriv K (Kernel.const T P)

theorem mixtureComponentDensity_eq_rnDeriv (t : T) :
    mixtureComponentDensity K P t =ᵐ[P] (K t).rnDeriv P :=
  Kernel.rnDeriv_eq_rnDeriv_measure

theorem mixtureComponentDensity_law (h : ∀ t, K t ≪ P) (t : T) :
    P.withDensity (mixtureComponentDensity K P t) = K t := by
  rw [withDensity_congr_ae (mixtureComponentDensity_eq_rnDeriv K P t)]
  exact Measure.withDensity_rnDeriv_eq _ _ (h t)

/-- Automatic construction instantiates the same supplied-density interface. -/
def jointDensityOfKernel : JointDensity K P where
  density := mixtureComponentDensity K P
  measurable_density := mixtureComponentDensity_measurable K P
  density_eq_rnDeriv := mixtureComponentDensity_eq_rnDeriv K P

/-- The component densities integrated over the mixing parameter. -/
def mixtureDensity (x : X) : ENNReal := ∫⁻ t, mixtureComponentDensity K P t x ∂π

omit [IsMarkovKernel K] [IsProbabilityMeasure P] in
theorem mixtureDensity_measurable : Measurable (mixtureDensity K P π) :=
  (mixtureComponentDensity_measurable K P).lintegral_prod_left'

/-- Tonelli on each measurable event identifies the integrated density with the mixture law. -/
theorem mixtureDensity_law (h : ∀ t, K t ≪ P) :
    P.withDensity (mixtureDensity K P π) = K ∘ₘ π :=
  (jointDensityOfKernel K P).mixture_law π h

/-- The mixture RN derivative equals the parameter integral of the joint density version. -/
theorem mixtureDensity_eq_rnDeriv (h : ∀ t, K t ≪ P) :
    mixtureDensity K P π =ᵐ[P] (K ∘ₘ π).rnDeriv P :=
  (jointDensityOfKernel K P).mixture_eq_rnDeriv π h

/-- For a pairwise equivalent family, the integrated denominator is positive and finite. -/
theorem mixtureDensity_pos_finite (h : ∀ s t, K s ≪ K t) (s : T) :
    ∀ᵐ x ∂K s, 0 < mixtureDensity K (K s) π x ∧ mixtureDensity K (K s) π x < ⊤ :=
  (jointDensityOfKernel K (K s)).mixture_pos_finite π (fun t => h t s)
    (component_mixture_equivalent K π h s).1
end FormalDP
end

end

section

/-! Change of reference for the squared likelihood distance in `lem:barycentric`. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] (P Q R : Measure X)
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R]

/-- The weighted squared difference under R equals the quotient energy under Q. -/
theorem likelihoodRatio_reference_energy_ae (hPR : P ≪ R) (hQR : Q ≪ R) :
    (fun x => likelihoodRatio R Q x *
      (likelihoodRatio P R x - likelihoodRatio Q R x)^2) =ᵐ[Q]
    (fun x => (likelihoodRatio P Q x - 1)^2 / likelihoodRatio R Q x) := by
  filter_upwards [Measure.rnDeriv_mul_rnDeriv (κ := Q) hPR,
    Measure.rnDeriv_mul_rnDeriv (κ := Q) hQR, Measure.rnDeriv_self Q,
    likelihoodRatio_pos_ae R Q hQR] with x hp hq hself hz
  have hp' : likelihoodRatio P R x * likelihoodRatio R Q x = likelihoodRatio P Q x := by
    simpa only [likelihoodRatio, Pi.mul_apply, ENNReal.toReal_mul] using
      congrArg ENNReal.toReal hp
  have hq' : likelihoodRatio Q R x * likelihoodRatio R Q x = 1 := by
    rw [hself] at hq
    simpa only [likelihoodRatio, Pi.mul_apply, ENNReal.toReal_mul, ENNReal.toReal_one] using
      congrArg ENNReal.toReal hq
  apply (eq_div_iff hz.ne').mpr
  rw [← hp', ← hq']
  ring

/-- Exact change-of-reference identity for Bochner integrals. The next theorem separately
tracks integrability, so this identity is not used as a finiteness certificate. -/
theorem likelihoodRatio_reference_energy_integral (hPR : P ≪ R) (hQR : Q ≪ R)
    (hRQ : R ≪ Q) :
    (∫ x, (likelihoodRatio P R x - likelihoodRatio Q R x)^2 ∂R) =
      ∫ x, (likelihoodRatio P Q x - 1)^2 / likelihoodRatio R Q x ∂Q := by
  rw [← integral_toReal_rnDeriv_mul hRQ]
  exact integral_congr_ae (likelihoodRatio_reference_energy_ae P Q R hPR hQR)

/-- Finiteness is transferred with the same exact weighted density identity. -/
theorem likelihoodRatio_reference_energy_integrable_iff (hPR : P ≪ R) (hQR : Q ≪ R)
    (hRQ : R ≪ Q) :
    Integrable (fun x => (likelihoodRatio P R x - likelihoodRatio Q R x)^2) R ↔
      Integrable (fun x => (likelihoodRatio P Q x - 1)^2 / likelihoodRatio R Q x) Q := by
  rw [← integrable_toReal_rnDeriv_mul_iff hRQ]
  exact integrable_congr (likelihoodRatio_reference_energy_ae P Q R hPR hQR)

variable {T : Type*} [MeasurableSpace T] (K : Kernel T X) [IsMarkovKernel K]
  (π : Measure T) [IsProbabilityMeasure π]

/-- Squared barycentric likelihood distance expressed under an arbitrary component law.
This reference change requires no countable-generation assumption. -/
theorem mixture_reference_energy_integral (h : ∀ s t, K s ≪ K t) (s t : T) :
    (∫ x, (likelihoodRatio (K t) (K ∘ₘ π) x - likelihoodRatio (K s) (K ∘ₘ π) x)^2
      ∂(K ∘ₘ π)) =
    ∫ x, (likelihoodRatio (K t) (K s) x - 1)^2 / likelihoodRatio (K ∘ₘ π) (K s) x ∂K s :=
  likelihoodRatio_reference_energy_integral (K t) (K s) (K ∘ₘ π)
    (component_mixture_equivalent K π h t).1
    (component_mixture_equivalent K π h s).1
    (component_mixture_equivalent K π h s).2
end FormalDP
end

end

section

/-! Real-valued mixture slices for the Jensen step of `lem:barycentric`. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace FormalDP
variable {T X : Type*} [MeasurableSpace T] [MeasurableSpace X]

variable [MeasurableSpace.CountablyGenerated X]
  (K : Kernel T X) [IsMarkovKernel K] (P : Measure X) [IsProbabilityMeasure P]
  (π : Measure T) [IsProbabilityMeasure π]

/-- No lower density bound is needed to make almost all mixing slices integrable. -/
theorem mixtureRealDensity_slices (h : ∀ t, K t ≪ P) :
    ∀ᵐ x ∂P, Integrable (fun t => (mixtureComponentDensity K P t x).toReal) π ∧
      (∫ t, (mixtureComponentDensity K P t x).toReal ∂π) =
        (mixtureDensity K P π x).toReal :=
  (jointDensityOfKernel K P).real_slices π h

/-- The real mixing integral is the real RN derivative of the actual mixture law. -/
theorem mixtureRealDensity_eq_rnDeriv (h : ∀ t, K t ≪ P) :
    (fun x => ∫ t, (mixtureComponentDensity K P t x).toReal ∂π) =ᵐ[P]
      fun x => ((K ∘ₘ π).rnDeriv P x).toReal :=
  (jointDensityOfKernel K P).real_integral_eq_rnDeriv π h

/-- For an equivalent family, almost every output slice has positive real densities a.e.
in the mixing parameter. The quantifier swap uses joint measurability. -/
theorem mixtureComponentDensity_real_pos_slices (h : ∀ s t, K s ≪ K t) (s : T) :
    ∀ᵐ x ∂K s, ∀ᵐ t ∂π, 0 < (mixtureComponentDensity K (K s) t x).toReal :=
  (jointDensityOfKernel K (K s)).real_pos_slices π (h s)

/-- The exponentiated log density is integrable on almost every mixing slice. -/
theorem mixture_log_exp_integrable (h : ∀ s t, K s ≪ K t) (s : T) :
    ∀ᵐ x ∂K s,
      Integrable (fun t => Real.exp (Real.log ((mixtureComponentDensity K (K s) t x).toReal))) π :=
  (jointDensityOfKernel K (K s)).log_exp_integrable π (fun t => h t s) (h s)

/-- Exponentiating the joint log density recovers the real mixture integral on good slices. -/
theorem mixture_log_exp_integral (h : ∀ s t, K s ≪ K t) (s : T) :
    ∀ᵐ x ∂K s,
      (∫ t, Real.exp (Real.log ((mixtureComponentDensity K (K s) t x).toReal)) ∂π) =
        (mixtureDensity K (K s) π x).toReal :=
  (jointDensityOfKernel K (K s)).log_exp_integral π (fun t => h t s) (h s)

end FormalDP
end

end

section

/-! Log integrability and Jensen for supplied jointly measurable density versions. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace FormalDP
variable {T X : Type*} [MeasurableSpace T] [MeasurableSpace X]

/-- Jensen's lower bound controls the positive part of the reciprocal-density error. -/
theorem reciprocal_error_le_exp_abs {z l : ℝ} (hz : Real.exp l ≤ z) :
    max (z⁻¹ - 1) 0 ≤ Real.exp |l| - 1 := by
  have hi : z⁻¹ ≤ Real.exp (-l) := by
    rw [Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos l) hz
  apply max_le
  · exact sub_le_sub_right (hi.trans (Real.exp_le_exp.mpr (neg_le_abs l))) 1
  · exact sub_nonneg.mpr (Real.one_le_exp (abs_nonneg l))

namespace JointDensity
variable {K : Kernel T X} [IsMarkovKernel K] {P : Measure X} [IsProbabilityMeasure P]
  (D : JointDensity K P) (π : Measure T) [IsProbabilityMeasure π]

def log (t : T) (x : X) : ℝ :=
  Real.log (D.density t x).toReal

omit [IsMarkovKernel K] [IsProbabilityMeasure P] in
theorem log_measurable :
    Measurable (fun z : T × X => D.log z.1 z.2) :=
  D.measurable_density.ennreal_toReal.log

omit [IsMarkovKernel K] [IsProbabilityMeasure P] in
theorem log_eq_privacyLoss (t : T) :
    D.log t =ᵐ[P] privacyLoss (K t) P := by
  filter_upwards [D.density_eq_rnDeriv t] with x hx
  exact congrArg (fun r : ENNReal => Real.log r.toReal) hx

/-- Uniform first moments make the jointly measurable log density integrable on the product. -/
theorem log_integrable_prod {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hPQ : ∀ t (a : RenyiOrder), renyiDivergence a (K t) P ≤ ((a : ℝ) * ρ : ℝ))
    (hQP : ∀ t (a : RenyiOrder), renyiDivergence a P (K t) ≤ ((a : ℝ) * ρ : ℝ)) :
    Integrable (fun z : T × X => D.log z.1 z.2) (π.prod P) := by
  have hm := (D.log_measurable).aestronglyMeasurable (μ := π.prod P)
  have hi (t : T) : Integrable (D.log t) P := by
    have ha := privacyLoss_power_integrable (K t) P hρ hρ1 (hPQ t) (hQP t) 1 (by norm_num)
    have hn : Integrable (fun x => ‖privacyLoss (K t) P x‖) P := by
      simpa only [pow_one, Real.norm_eq_abs] using ha
    exact ((integrable_norm_iff (privacyLoss_measurable (K t) P).aestronglyMeasurable).mp hn).congr
      (D.log_eq_privacyLoss t).symm
  apply (integrable_prod_iff hm).mpr
  refine ⟨Filter.Eventually.of_forall hi, ?_⟩
  apply (integrable_const (2 * Real.exp 2 * Real.sqrt ρ : ℝ)).mono'
    hm.norm.integral_prod_right'
  apply Filter.Eventually.of_forall
  intro t
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  have he : (∫ x, ‖D.log t x‖ ∂P) = ∫ x, |privacyLoss (K t) P x| ∂P := by
    apply integral_congr_ae
    filter_upwards [D.log_eq_privacyLoss t] with x hx
    rw [hx, Real.norm_eq_abs]
  rw [he]
  simpa only [Nat.cast_one, one_pow, pow_one, one_add_one_eq_two] using
    privacyLoss_integral_power_le (K t) P hρ hρ1 (hPQ t) (hQP t) 1 (by norm_num)

theorem log_integrable_slices {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hPQ : ∀ t (a : RenyiOrder), renyiDivergence a (K t) P ≤ ((a : ℝ) * ρ : ℝ))
    (hQP : ∀ t (a : RenyiOrder), renyiDivergence a P (K t) ≤ ((a : ℝ) * ρ : ℝ)) :
    ∀ᵐ x ∂P, Integrable (fun t => D.log t x) π :=
  (D.log_integrable_prod π hρ hρ1 hPQ hQP).prod_left_ae

/-- Jensen's denominator lower bound from supplied joint density data. -/
theorem exp_log_lower {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hKP : ∀ t (a : RenyiOrder), renyiDivergence a (K t) P ≤ ((a : ℝ) * ρ : ℝ))
    (hPK : ∀ t (a : RenyiOrder), renyiDivergence a P (K t) ≤ ((a : ℝ) * ρ : ℝ)) :
    ∀ᵐ x ∂P, Real.exp (∫ t, D.log t x ∂π) ≤ (D.mixture π x).toReal := by
  have hac : ∀ t, K t ≪ P := fun t =>
    ((renyiDivergence_le_iff_ac_integral renyiOrderTwo (K t) P (2 * ρ)).mp
      (hKP t renyiOrderTwo)).1
  have hca : ∀ t, P ≪ K t := fun t =>
    ((renyiDivergence_le_iff_ac_integral renyiOrderTwo P (K t) (2 * ρ)).mp
      (hPK t renyiOrderTwo)).1
  filter_upwards [D.log_integrable_slices π hρ hρ1 hKP hPK,
    D.log_exp_integrable π hac hca, D.log_exp_integral π hac hca] with x hi he hz
  rw [← hz]
  exact convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (Filter.Eventually.of_forall fun _ => Set.mem_univ _) hi he

/-- Positive reciprocal error controlled by the average log, without countability assumptions. -/
theorem reciprocal_error {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hKP : ∀ t (a : RenyiOrder), renyiDivergence a (K t) P ≤ ((a : ℝ) * ρ : ℝ))
    (hPK : ∀ t (a : RenyiOrder), renyiDivergence a P (K t) ≤ ((a : ℝ) * ρ : ℝ)) :
    ∀ᵐ x ∂P, max ((D.mixture π x).toReal⁻¹ - 1) 0 ≤
      Real.exp |∫ t, D.log t x ∂π| - 1 :=
  (D.exp_log_lower π hρ hρ1 hKP hPK).mono fun _ hx => reciprocal_error_le_exp_abs hx
end JointDensity
end FormalDP
end

end

section

/-! Jensen control for the exponential-increment moments in `lem:barycentric`. -/
noncomputable section
open MeasureTheory
namespace FormalDP

/-- The exponential increment of absolute value is convex and nonnegative. -/
theorem convexOn_exp_abs_sub_one :
    ConvexOn ℝ Set.univ (fun x : ℝ => Real.exp |x| - 1) := by
  have hn : ConvexOn ℝ Set.univ (fun x : ℝ => |x|) := by
    convert! (convexOn_norm (E := ℝ) convex_univ) using 1
  have he : ConvexOn ℝ Set.univ (fun x : ℝ => Real.exp |x|) := by
    refine ⟨convex_univ, ?_⟩
    intro x hx y hy a b ha hb hab
    exact (Real.exp_le_exp.mpr (hn.2 hx hy ha hb hab)).trans
      (convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab)
  convert! he.sub (concaveOn_const (1 : ℝ) convex_univ) using 1

theorem convexOn_exp_abs_sub_one_pow (m : ℕ) :
    ConvexOn ℝ Set.univ (fun x : ℝ => (Real.exp |x| - 1)^m) := by
  exact convexOn_exp_abs_sub_one.pow
    (fun x _ => sub_nonneg.mpr (Real.one_le_exp (abs_nonneg x))) m

theorem continuous_exp_abs_sub_one_pow (m : ℕ) :
    Continuous (fun x : ℝ => (Real.exp |x| - 1)^m) := by
  fun_prop

variable {T X : Type*} [MeasurableSpace T] [MeasurableSpace X]
  {π : Measure T} [IsProbabilityMeasure π]

/-- Full Jensen inequality for every exponential-increment power, with both integrability
hypotheses explicit. -/
theorem exp_abs_integral_sub_one_pow_le {f : T → ℝ} (hf : Integrable f π) (m : ℕ)
    (hg : Integrable (fun t => (Real.exp |f t| - 1)^m) π) :
    (Real.exp |∫ t, f t ∂π| - 1)^m ≤ ∫ t, (Real.exp |f t| - 1)^m ∂π :=
  (convexOn_exp_abs_sub_one_pow m).map_integral_le
    (continuous_exp_abs_sub_one_pow m).continuousOn isClosed_univ
    (Filter.Eventually.of_forall fun _ => Set.mem_univ _) hf hg

variable {P : Measure X} [IsProbabilityMeasure P]

/-- Product integrability supplies both good slices required by Jensen. -/
theorem exp_abs_average_power_ae {f : T × X → ℝ} (hf : Integrable f (π.prod P))
    (m : ℕ) (hg : Integrable (fun z => (Real.exp |f z| - 1)^m) (π.prod P)) :
    ∀ᵐ x ∂P, (Real.exp |∫ t, f (t, x) ∂π| - 1)^m ≤
      ∫ t, (Real.exp |f (t, x)| - 1)^m ∂π := by
  filter_upwards [hf.prod_left_ae, hg.prod_left_ae] with x hx hy
  exact exp_abs_integral_sub_one_pow_le hx m hy

/-- Jensen and Fubini transfer any integrable joint exponential-increment moment
to the parameter average, including its integrability. -/
theorem exp_abs_average_power_integrable_bound {f : T × X → ℝ}
    (hf : Integrable f (π.prod P)) (m : ℕ)
    (hg : Integrable (fun z => (Real.exp |f z| - 1)^m) (π.prod P)) :
    Integrable (fun x => (Real.exp |∫ t, f (t, x) ∂π| - 1)^m) P ∧
      (∫ x, (Real.exp |∫ t, f (t, x) ∂π| - 1)^m ∂P) ≤
        ∫ z, (Real.exp |f z| - 1)^m ∂(π.prod P) := by
  have hnonneg (x : X) : 0 ≤ (Real.exp |∫ t, f (t, x) ∂π| - 1)^m :=
    pow_nonneg (sub_nonneg.mpr (Real.one_le_exp (abs_nonneg _))) m
  have hmeas : AEStronglyMeasurable (fun x => (Real.exp |∫ t, f (t, x) ∂π| - 1)^m) P :=
    (continuous_exp_abs_sub_one_pow m).comp_aestronglyMeasurable hf.integral_prod_right.aestronglyMeasurable
  have hi : Integrable (fun x => (Real.exp |∫ t, f (t, x) ∂π| - 1)^m) P := by
    apply hg.integral_prod_right.mono' hmeas
    filter_upwards [exp_abs_average_power_ae hf m hg] with x hx
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hnonneg x)] using hx
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ x, ∫ t, (Real.exp |f (t, x)| - 1)^m ∂π ∂P :=
      integral_mono_ae hi hg.integral_prod_right (exp_abs_average_power_ae hf m hg)
    _ = _ := (integral_prod_symm _ hg).symm
end FormalDP
end

end
