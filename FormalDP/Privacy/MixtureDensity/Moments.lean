import FormalDP.Privacy.MixtureDensity.Density
import FormalDP.Privacy.PrivacyLoss

/-!
# Privacy / MixtureDensity / Moments

Jensen’s inequality controls moments of log densities and reciprocal mixture densities.
-/

section

/-! Integrable log-density slices and Jensen for `lem:barycentric`. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace FormalDP
variable {T X : Type*} [MeasurableSpace T] [MeasurableSpace X]
  [MeasurableSpace.CountablyGenerated X]
  (K : Kernel T X) [IsMarkovKernel K] (P : Measure X) [IsProbabilityMeasure P]
  (π : Measure T) [IsProbabilityMeasure π]

def mixtureLogDensity (t : T) (x : X) : ℝ :=
  Real.log (mixtureComponentDensity K P t x).toReal

omit [IsMarkovKernel K] [IsProbabilityMeasure P] in
theorem mixtureLogDensity_measurable :
    Measurable (fun z : T × X => mixtureLogDensity K P z.1 z.2) :=
  (mixtureComponentDensity_measurable K P).ennreal_toReal.log

theorem mixtureLogDensity_eq_privacyLoss (t : T) :
    mixtureLogDensity K P t =ᵐ[P] privacyLoss (K t) P := by
  filter_upwards [mixtureComponentDensity_eq_rnDeriv K P t] with x hx
  exact congrArg (fun r : ENNReal => Real.log r.toReal) hx

/-- Uniform first moments make the jointly measurable log density integrable on the product. -/
theorem mixtureLogDensity_integrable_prod {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hPQ : ∀ t (a : RenyiOrder), renyiDivergence a (K t) P ≤ ((a : ℝ) * ρ : ℝ))
    (hQP : ∀ t (a : RenyiOrder), renyiDivergence a P (K t) ≤ ((a : ℝ) * ρ : ℝ)) :
    Integrable (fun z : T × X => mixtureLogDensity K P z.1 z.2) (π.prod P) :=
  (jointDensityOfKernel K P).log_integrable_prod π hρ hρ1 hPQ hQP

theorem mixtureLogDensity_integrable_slices {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hPQ : ∀ t (a : RenyiOrder), renyiDivergence a (K t) P ≤ ((a : ℝ) * ρ : ℝ))
    (hQP : ∀ t (a : RenyiOrder), renyiDivergence a P (K t) ≤ ((a : ℝ) * ρ : ℝ)) :
    ∀ᵐ x ∂P, Integrable (fun t => mixtureLogDensity K P t x) π :=
  (mixtureLogDensity_integrable_prod K P π hρ hρ1 hPQ hQP).prod_left_ae

/-- Jensen's exponential lower bound for the actual mixture denominator. -/
theorem mixtureDensity_exp_log_lower {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (h : ∀ s t (a : RenyiOrder), renyiDivergence a (K s) (K t) ≤ ((a : ℝ) * ρ : ℝ))
    (s : T) :
    ∀ᵐ x ∂K s, Real.exp (∫ t, mixtureLogDensity K (K s) t x ∂π) ≤
      (mixtureDensity K (K s) π x).toReal :=
  (jointDensityOfKernel K (K s)).exp_log_lower π hρ hρ1 (fun t => h t s) (h s)

theorem mixtureDensity_reciprocal_error {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (h : ∀ s t (a : RenyiOrder), renyiDivergence a (K s) (K t) ≤ ((a : ℝ) * ρ : ℝ))
    (s : T) :
    ∀ᵐ x ∂K s, max ((mixtureDensity K (K s) π x).toReal⁻¹ - 1) 0 ≤
      Real.exp |∫ t, mixtureLogDensity K (K s) t x ∂π| - 1 :=
  (mixtureDensity_exp_log_lower K π hρ hρ1 h s).mono fun _ hx => reciprocal_error_le_exp_abs hx

end FormalDP
end

end

section

/-! Uniform moments for supplied jointly measurable density versions. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace FormalDP
variable {T X : Type*} [MeasurableSpace T] [MeasurableSpace X]
  {π : Measure T} [IsProbabilityMeasure π] {P : Measure X} [IsProbabilityMeasure P]

/-- A uniform bound on nonnegative slice integrals gives product integrability and
preserves the same bound after mixing. -/
theorem integrable_prod_bound_of_nonneg {f : T × X → ℝ} (hf : Measurable f)
    (hn : ∀ z, 0 ≤ f z) (hi : ∀ t, Integrable (fun x => f (t, x)) P)
    {C : ℝ} (hb : ∀ t, ∫ x, f (t, x) ∂P ≤ C) :
    Integrable f (π.prod P) ∧ (∫ z, f z ∂(π.prod P)) ≤ C := by
  have hfm := hf.aestronglyMeasurable (μ := π.prod P)
  have hip : Integrable f (π.prod P) := by
    apply (integrable_prod_iff hfm).mpr
    refine ⟨Filter.Eventually.of_forall hi, ?_⟩
    apply (integrable_const C).mono' hfm.norm.integral_prod_right'
    apply Filter.Eventually.of_forall
    intro t
    have hnint : 0 ≤ ∫ x, f (t, x) ∂P := integral_nonneg fun x => hn (t, x)
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hn _), abs_of_nonneg hnint] using hb t
  refine ⟨hip, ?_⟩
  rw [integral_prod _ hip]
  have he := integral_mono hip.integral_prod_left (integrable_const C) hb
  simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using he

namespace JointDensity
variable {K : Kernel T X} [IsMarkovKernel K] (D : JointDensity K P)
  (π : Measure T) [IsProbabilityMeasure π]

/-- Uniform component privacy-loss moments control the actual joint log-density moment. -/
theorem log_exp_power_prod {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hPQ : ∀ t (a : RenyiOrder), renyiDivergence a (K t) P ≤ ((a : ℝ) * ρ : ℝ))
    (hQP : ∀ t (a : RenyiOrder), renyiDivergence a P (K t) ≤ ((a : ℝ) * ρ : ℝ))
    (m : ℕ) (hm : 1 ≤ m) :
    Integrable (fun z : T × X => (Real.exp |D.log z.1 z.2| - 1)^m) (π.prod P) ∧
      (∫ z, (Real.exp |D.log z.1 z.2| - 1)^m ∂(π.prod P)) ≤
        2 * Real.exp ((2 * (m : ℝ))^2 + 2 * m) * ρ ^ ((m : ℝ) / 2) := by
  have he (t : T) : (fun x => (Real.exp |D.log t x| - 1)^m) =ᵐ[P]
      fun x => (Real.exp |privacyLoss (K t) P x| - 1)^m := by
    filter_upwards [D.log_eq_privacyLoss t] with x hx
    rw [hx]
  apply integrable_prod_bound_of_nonneg
    ((continuous_exp_abs_sub_one_pow m).measurable.comp (D.log_measurable))
    (fun z => pow_nonneg (sub_nonneg.mpr (Real.one_le_exp (abs_nonneg _))) m)
  · intro t
    exact (privacyLoss_exp_power_integrable (K t) P hρ hρ1 (hPQ t) (hQP t) m hm).congr (he t).symm
  · intro t
    dsimp only [Function.comp_apply]
    rw [integral_congr_ae (he t)]
    exact privacyLoss_integral_exp_power_rate (K t) P hρ hρ1 (hPQ t) (hQP t) m hm

/-- The actual parameter-average log density inherits the same uniform moment rate. -/
theorem log_average_exp_power {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hPQ : ∀ t (a : RenyiOrder), renyiDivergence a (K t) P ≤ ((a : ℝ) * ρ : ℝ))
    (hQP : ∀ t (a : RenyiOrder), renyiDivergence a P (K t) ≤ ((a : ℝ) * ρ : ℝ))
    (m : ℕ) (hm : 1 ≤ m) :
    Integrable (fun x => (Real.exp |∫ t, D.log t x ∂π| - 1)^m) P ∧
      (∫ x, (Real.exp |∫ t, D.log t x ∂π| - 1)^m ∂P) ≤
        2 * Real.exp ((2 * (m : ℝ))^2 + 2 * m) * ρ ^ ((m : ℝ) / 2) := by
  have hg := D.log_exp_power_prod π hρ hρ1 hPQ hQP m hm
  have hj := exp_abs_average_power_integrable_bound
    (D.log_integrable_prod π hρ hρ1 hPQ hQP) m hg.1
  exact ⟨hj.1, hj.2.trans hg.2⟩

/-- The denominator-control term has a uniform second moment of order rho. -/
theorem log_average_second_moment {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hPQ : ∀ t (a : RenyiOrder), renyiDivergence a (K t) P ≤ ((a : ℝ) * ρ : ℝ))
    (hQP : ∀ t (a : RenyiOrder), renyiDivergence a P (K t) ≤ ((a : ℝ) * ρ : ℝ)) :
    Integrable (fun x => (Real.exp |∫ t, D.log t x ∂π| - 1)^2) P ∧
      (∫ x, (Real.exp |∫ t, D.log t x ∂π| - 1)^2 ∂P) ≤
        2 * Real.exp 20 * ρ := by
  have he := D.log_average_exp_power π hρ hρ1 hPQ hQP 2 (by norm_num)
  norm_num at he
  exact he
/-- The actual reciprocal-density error has a uniform integrable second moment. -/
theorem reciprocal_second_moment {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hPQ : ∀ t (a : RenyiOrder), renyiDivergence a (K t) P ≤ ((a : ℝ) * ρ : ℝ))
    (hQP : ∀ t (a : RenyiOrder), renyiDivergence a P (K t) ≤ ((a : ℝ) * ρ : ℝ)) :
    Integrable (fun x => (max ((D.mixture π x).toReal⁻¹ - 1) 0)^2) P ∧
      (∫ x, (max ((D.mixture π x).toReal⁻¹ - 1) 0)^2 ∂P) ≤
        2 * Real.exp 20 * ρ := by
  have ha := D.log_average_second_moment π hρ hρ1 hPQ hQP
  have hb : ∀ᵐ x ∂P, (max ((D.mixture π x).toReal⁻¹ - 1) 0)^2 ≤
      (Real.exp |∫ t, D.log t x ∂π| - 1)^2 := by
    filter_upwards [D.reciprocal_error π hρ hρ1 hPQ hQP] with x hx
    exact pow_le_pow_left₀ (le_max_right _ _) hx 2
  have hm : Measurable (fun x => (max ((D.mixture π x).toReal⁻¹ - 1) 0)^2) :=
    ((((D.mixture_measurable π).ennreal_toReal.inv.sub_const 1).max measurable_const).pow_const 2)
  have hi : Integrable (fun x => (max ((D.mixture π x).toReal⁻¹ - 1) 0)^2) P := by
    apply ha.1.mono' hm.aestronglyMeasurable
    filter_upwards [hb] with x hx
    have hn : 0 ≤ (max ((D.mixture π x).toReal⁻¹ - 1) 0)^2 := sq_nonneg _
    simpa only [Real.norm_eq_abs, abs_of_nonneg hn] using hx
  exact ⟨hi, (integral_mono_ae hi ha.1 hb).trans ha.2⟩

end JointDensity
end FormalDP
end

end

section

/-! Uniform exponential-increment moments of the average log density.
Manuscript: `lem:barycentric`, denominator-error moment input. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace FormalDP
variable {T X : Type*} [MeasurableSpace T] [MeasurableSpace X]
  {π : Measure T} [IsProbabilityMeasure π] {P : Measure X} [IsProbabilityMeasure P]

variable [MeasurableSpace.CountablyGenerated X]
  (K : Kernel T X) [IsMarkovKernel K] (P : Measure X) [IsProbabilityMeasure P]
  (π : Measure T) [IsProbabilityMeasure π]

/-- Uniform component privacy-loss moments control the actual joint log-density moment. -/
theorem mixtureLogDensity_exp_power_prod {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hPQ : ∀ t (a : RenyiOrder), renyiDivergence a (K t) P ≤ ((a : ℝ) * ρ : ℝ))
    (hQP : ∀ t (a : RenyiOrder), renyiDivergence a P (K t) ≤ ((a : ℝ) * ρ : ℝ))
    (m : ℕ) (hm : 1 ≤ m) :
    Integrable (fun z : T × X => (Real.exp |mixtureLogDensity K P z.1 z.2| - 1)^m) (π.prod P) ∧
      (∫ z, (Real.exp |mixtureLogDensity K P z.1 z.2| - 1)^m ∂(π.prod P)) ≤
        2 * Real.exp ((2 * (m : ℝ))^2 + 2 * m) * ρ ^ ((m : ℝ) / 2) :=
  (jointDensityOfKernel K P).log_exp_power_prod π hρ hρ1 hPQ hQP m hm

/-- The actual parameter-average log density inherits the same uniform moment rate. -/
theorem mixtureLogDensity_average_exp_power {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hPQ : ∀ t (a : RenyiOrder), renyiDivergence a (K t) P ≤ ((a : ℝ) * ρ : ℝ))
    (hQP : ∀ t (a : RenyiOrder), renyiDivergence a P (K t) ≤ ((a : ℝ) * ρ : ℝ))
    (m : ℕ) (hm : 1 ≤ m) :
    Integrable (fun x => (Real.exp |∫ t, mixtureLogDensity K P t x ∂π| - 1)^m) P ∧
      (∫ x, (Real.exp |∫ t, mixtureLogDensity K P t x ∂π| - 1)^m ∂P) ≤
        2 * Real.exp ((2 * (m : ℝ))^2 + 2 * m) * ρ ^ ((m : ℝ) / 2) :=
  (jointDensityOfKernel K P).log_average_exp_power π hρ hρ1 hPQ hQP m hm

/-- The denominator-control term has a uniform second moment of order rho. -/
theorem mixtureLogDensity_average_second_moment {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (h : ∀ s t (a : RenyiOrder), renyiDivergence a (K s) (K t) ≤ ((a : ℝ) * ρ : ℝ))
    (s : T) :
    Integrable (fun x => (Real.exp |∫ t, mixtureLogDensity K (K s) t x ∂π| - 1)^2) (K s) ∧
      (∫ x, (Real.exp |∫ t, mixtureLogDensity K (K s) t x ∂π| - 1)^2 ∂K s) ≤
        2 * Real.exp 20 * ρ :=
  (jointDensityOfKernel K (K s)).log_average_second_moment π hρ hρ1 (fun t => h t s) (h s)

/-- The actual reciprocal-density error has a uniform integrable second moment. -/
theorem mixtureDensity_reciprocal_second_moment {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (h : ∀ s t (a : RenyiOrder), renyiDivergence a (K s) (K t) ≤ ((a : ℝ) * ρ : ℝ))
    (s : T) :
    Integrable (fun x => (max ((mixtureDensity K (K s) π x).toReal⁻¹ - 1) 0)^2) (K s) ∧
      (∫ x, (max ((mixtureDensity K (K s) π x).toReal⁻¹ - 1) 0)^2 ∂K s) ≤
        2 * Real.exp 20 * ρ :=
  (jointDensityOfKernel K (K s)).reciprocal_second_moment π hρ hρ1 (fun t => h t s) (h s)

end FormalDP
end

end
