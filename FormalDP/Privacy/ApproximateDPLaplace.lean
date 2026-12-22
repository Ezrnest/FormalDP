import FormalDP.Probability.Laplace
import FormalDP.Probability.Kernels
import FormalDP.Privacy.ApproximateDP
import Mathlib.Probability.Kernel.Composition.Prod

/-!
# Pure approximate-DP Laplace release

This module connects the existing location-scale Laplace law to the event-wise
approximate-DP interface.  The release is represented as an actual Markov
kernel obtained by adding independent Laplace noise to a real query.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP

variable {X : Type*} [MeasurableSpace X] {n : ℕ}

/-- Kernel which adds a location-independent Laplace noise law to a real query. -/
def laplaceKernel (b : ℝ) : Kernel ℝ ℝ :=
  (Kernel.id ×ₖ Kernel.const ℝ (laplaceLocationLaw 0 b)).map
    (fun p : ℝ × ℝ => p.1 + p.2)

instance laplaceKernel_isMarkov (b : ℝ) : IsMarkovKernel (laplaceKernel b) := by
  unfold laplaceKernel
  exact Kernel.IsMarkovKernel.map _ (by fun_prop)

@[simp] theorem laplaceKernel_apply (b : ℝ) (x : ℝ) :
    laplaceKernel b x = laplaceLocationLaw x b := by
  rw [laplaceKernel, Kernel.map_apply _ (by fun_prop), Kernel.prod_apply]
  rw [Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  change (laplaceLocationLaw 0 b).map (fun z : ℝ => x + z) = _
  rw [laplaceLocationLaw, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext z
  simp

/-- The query followed by additive Laplace noise, as a dataset mechanism. -/
def laplaceRelease (q : Dataset X n → ℝ) (hq : Measurable q) (b : ℝ) :
    Mechanism X ℝ n where
  kernel := (laplaceKernel b).comap q hq
  markov := inferInstance

@[simp] theorem laplaceRelease_apply (q : Dataset X n → ℝ) (hq : Measurable q)
    (b : ℝ) (S : Dataset X n) :
    (laplaceRelease q hq b).kernel S = laplaceLocationLaw (q S) b := by
  rw [laplaceRelease, Kernel.comap_apply, laplaceKernel_apply]

lemma laplaceLocationPDF_le_mul (θ η b x : ℝ) (hb : 0 < b) :
    laplaceLocationPDF θ b x ≤
      Real.exp (|θ - η| / b) * laplaceLocationPDF η b x := by
  rw [laplaceLocationPDF_eq_exp θ x hb, laplaceLocationPDF_eq_exp η x hb]
  have htri : |x - η| ≤ |x - θ| + |θ - η| := by
    calc
      |x - η| = |(x - θ) + (θ - η)| := by ring_nf
      _ ≤ |x - θ| + |θ - η| := abs_add_le _ _
  have hdiv : -|x - θ| / b ≤ |θ - η| / b - |x - η| / b := by
    calc
      -|x - θ| / b ≤ (|θ - η| - |x - η|) / b :=
        (div_le_div_iff_of_pos_right hb).mpr (by linarith)
      _ = |θ - η| / b - |x - η| / b := by ring
  have hexp : Real.exp (-|x - θ| / b) ≤
      Real.exp (|θ - η| / b - |x - η| / b) := Real.exp_le_exp.mpr hdiv
  calc
    Real.exp (-|x - θ| / b) / (2 * b) ≤
        Real.exp (|θ - η| / b - |x - η| / b) / (2 * b) :=
      div_le_div_of_nonneg_right hexp (by positivity)
    _ = Real.exp (|θ - η| / b) * (Real.exp (-|x - η| / b) / (2 * b)) := by
      have he : Real.exp (|θ - η| / b - |x - η| / b) =
          Real.exp (|θ - η| / b) * Real.exp (-|x - η| / b) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [he]
      ring

lemma laplaceLocationLaw_event_le (θ η b : ℝ) (hb : 0 < b)
    {A : Set ℝ} (hA : MeasurableSet A) :
    laplaceLocationLaw θ b A ≤
      ENNReal.ofReal (Real.exp (|θ - η| / b)) * laplaceLocationLaw η b A := by
  rw [← laplaceLocationPDF_law θ hb, ← laplaceLocationPDF_law η hb]
  rw [withDensity_apply _ hA, withDensity_apply _ hA]
  calc
    (∫⁻ x in A, ENNReal.ofReal (laplaceLocationPDF θ b x) ∂volume) ≤
        ∫⁻ x in A, ENNReal.ofReal
          (Real.exp (|θ - η| / b) * laplaceLocationPDF η b x) ∂volume := by
      apply lintegral_mono_ae
      filter_upwards [] with x
      exact ENNReal.ofReal_le_ofReal (laplaceLocationPDF_le_mul θ η b x hb)
    _ = ENNReal.ofReal (Real.exp (|θ - η| / b)) *
        (∫⁻ x in A, ENNReal.ofReal (laplaceLocationPDF η b x) ∂volume) := by
      calc
        (∫⁻ x in A, ENNReal.ofReal
            (Real.exp (|θ - η| / b) * laplaceLocationPDF η b x) ∂volume) =
            ∫⁻ x in A, ENNReal.ofReal (Real.exp (|θ - η| / b)) *
              ENNReal.ofReal (laplaceLocationPDF η b x) ∂volume := by
          apply lintegral_congr_ae
          filter_upwards [] with x
          rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
        _ = _ := by
          apply MeasureTheory.lintegral_const_mul
          have hm : Measurable (fun x : ℝ => laplaceLocationPDF η b x) := by
            rw [show (fun x : ℝ => laplaceLocationPDF η b x) =
                (fun x => Real.exp (-|x - η| / b) / (2 * b)) by
              funext x
              rw [laplaceLocationPDF_eq_exp η x hb]]
            fun_prop
          exact hm.ennreal_ofReal

/-- A unit-sensitive query released with noise `Laplace(0, ε⁻¹)` is pure
`ε`-DP.  The theorem is stated with a direct adjacent-dataset sensitivity
condition so it can be reused without choosing a separate query wrapper. -/
theorem isApproxDP_laplaceRelease_unit
    (q : Dataset X n → ℝ) (hq : Measurable q) {ε : ℝ} (hε : 0 < ε)
    (hsens : ∀ S T : Dataset X n, Adjacent S T → |q S - q T| ≤ 1) :
    IsApproxDP (laplaceRelease q hq ε⁻¹) ε 0 := by
  intro S T hST A hA
  have hb : 0 < ε⁻¹ := inv_pos.mpr hε
  have hdist : |q S - q T| / ε⁻¹ ≤ ε := by
    rw [div_inv_eq_mul]
    calc
      |q S - q T| * ε ≤ 1 * ε :=
        mul_le_mul_of_nonneg_right (hsens S T hST) hε.le
      _ = ε := one_mul _
  have hfactor : ENNReal.ofReal (Real.exp (|q S - q T| / ε⁻¹)) ≤
      ENNReal.ofReal (Real.exp ε) :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hdist)
  rw [laplaceRelease_apply q hq ε⁻¹ S, laplaceRelease_apply q hq ε⁻¹ T]
  calc
    laplaceLocationLaw (q S) ε⁻¹ A ≤
        ENNReal.ofReal (Real.exp (|q S - q T| / ε⁻¹)) *
          laplaceLocationLaw (q T) ε⁻¹ A :=
      laplaceLocationLaw_event_le (q S) (q T) ε⁻¹ hb hA
    _ ≤ ENNReal.ofReal (Real.exp ε) * laplaceLocationLaw (q T) ε⁻¹ A :=
      mul_le_mul_of_nonneg_right hfactor bot_le
    _ = approxDPFactor ε * laplaceLocationLaw (q T) ε⁻¹ A + approxDPDefect 0 := by
      simp [approxDPFactor, approxDPDefect]

/- The same release interface at an arbitrary positive sensitivity scale. -/
theorem isApproxDP_laplaceRelease_of_sensitivity
    (q : Dataset X n → ℝ) (hq : Measurable q) {ε s : ℝ}
    (hε : 0 < ε) (hs : 0 < s)
    (hsens : ∀ S T : Dataset X n, Adjacent S T → |q S - q T| ≤ s) :
    IsApproxDP (laplaceRelease q hq (s / ε)) ε 0 := by
  intro S T hST A hA
  have hb : 0 < s / ε := div_pos hs hε
  have hdist : |q S - q T| / (s / ε) ≤ ε := by
    apply (div_le_iff₀ hb).2
    calc
      |q S - q T| ≤ s := hsens S T hST
      _ = ε * (s / ε) := by field_simp
  have hfactor : ENNReal.ofReal (Real.exp (|q S - q T| / (s / ε))) ≤
      ENNReal.ofReal (Real.exp ε) :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hdist)
  rw [laplaceRelease_apply q hq (s / ε) S, laplaceRelease_apply q hq (s / ε) T]
  calc
    laplaceLocationLaw (q S) (s / ε) A ≤
        ENNReal.ofReal (Real.exp (|q S - q T| / (s / ε))) *
          laplaceLocationLaw (q T) (s / ε) A :=
      laplaceLocationLaw_event_le (q S) (q T) (s / ε) hb hA
    _ ≤ ENNReal.ofReal (Real.exp ε) * laplaceLocationLaw (q T) (s / ε) A :=
      mul_le_mul_of_nonneg_right hfactor bot_le
    _ = approxDPFactor ε * laplaceLocationLaw (q T) (s / ε) A + approxDPDefect 0 := by
      simp [approxDPFactor, approxDPDefect]

end FormalDP
end
