import FormalDP.PrivateStatistics.ProfileRisk

/-!
# PrivateStatistics / Risk / ProfileTransfer

A measurable-input form of the fixed-kernel profile-risk comparison.  The
profile inequality is used pointwise on two input queries and then integrated
under an arbitrary probability law.  The distance field remains inside the
integral, which is the finite-sample interface needed before a concrete
histogram or concentration argument supplies its moments.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace FormalDP

variable {X E Z : Type*} [MeasurableSpace X] [MeasurableSpace E]
  [MeasurableSpace Z] [PseudoMetricSpace E]

/-- Integrate the bounded-loss profile comparison along two measurable input
queries.  The ideal and actual input laws may be different pointwise, while
all sampling randomness is carried by the common probability measure `P`.
No integrability of the distance field is assumed; the extended integral keeps
that obligation explicit for later applications. -/
theorem ProfileKernel.profileRisk_le_of_query_dist_field
    {κ : ℝ} (K : ProfileKernel κ E Z)
    (P : Measure X) [IsProbabilityMeasure P]
    (q r : X → E) (hq : Measurable q)
    (d : X → ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hqr : ∀ x, dist (q x) (r x) ≤ d x)
    (loss : Z → ℝ≥0∞) (hloss : Measurable loss)
    (B : NNReal) (hB : ∀ z, loss z ≤ B) :
    profileRisk K (P.map q) loss ≤
      ∫⁻ x, profileFactor κ (d x) *
          (∫⁻ z, loss z ∂K.kernel (r x)) +
        (B : ℝ≥0∞) * profileDefect κ (d x) ∂P := by
  have hinner : Measurable
      (fun y : E => ∫⁻ z, loss z ∂K.kernel y) :=
    Measurable.lintegral_kernel (κ := K.kernel) hloss
  unfold profileRisk
  rw [MeasureTheory.lintegral_map' hinner.aemeasurable hq.aemeasurable]
  apply lintegral_mono
  intro x
  calc
    (∫⁻ z, loss z ∂K.kernel (q x)) ≤
        profileFactor κ (dist (q x) (r x)) *
            (∫⁻ z, loss z ∂K.kernel (r x)) +
          (B : ℝ≥0∞) * profileDefect κ (dist (q x) (r x)) :=
      K.loss_lintegral_le_of_profile (q x) (r x) loss hloss B hB
    _ ≤ profileFactor κ (d x) *
          (∫⁻ z, loss z ∂K.kernel (r x)) +
        (B : ℝ≥0∞) * profileDefect κ (d x) := by
      have hd : 0 ≤ d x := (dist_nonneg.trans (hqr x))
      gcongr
      · exact profileFactor_mono_of_le hκ (hqr x)
      · exact profileDefect_mono_of_le hκ hκ1 dist_nonneg (hqr x)

/-- Constant-radius specialization of the measurable-input profile-risk
comparison.  It is convenient when a finite mechanism supplies a uniform
sensitivity bound before the risk calculation. -/
theorem ProfileKernel.profileRisk_le_of_query_dist_bound
    {κ : ℝ} (K : ProfileKernel κ E Z)
    (P : Measure X) [IsProbabilityMeasure P]
    (q r : X → E) (hq : Measurable q) (hr : Measurable r)
    (d : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hqr : ∀ x, dist (q x) (r x) ≤ d)
    (loss : Z → ℝ≥0∞) (hloss : Measurable loss)
    (B : NNReal) (hB : ∀ z, loss z ≤ B) :
    profileRisk K (P.map q) loss ≤
      profileFactor κ d * profileRisk K (P.map r) loss +
        (B : ℝ≥0∞) * profileDefect κ d := by
  have hfield := K.profileRisk_le_of_query_dist_field P q r hq
    (fun _ => d) hκ hκ1 hqr loss hloss B hB
  have hinner : Measurable
      (fun y : E => ∫⁻ z, loss z ∂K.kernel y) :=
    Measurable.lintegral_kernel (κ := K.kernel) hloss
  have hrinner : Measurable
      (fun x : X => ∫⁻ z, loss z ∂K.kernel (r x)) := hinner.comp hr
  calc
    profileRisk K (P.map q) loss ≤
        ∫⁻ x, profileFactor κ d *
          (∫⁻ z, loss z ∂K.kernel (r x)) +
          (B : ℝ≥0∞) * profileDefect κ d ∂P := hfield
    _ = profileFactor κ d * profileRisk K (P.map r) loss +
          (B : ℝ≥0∞) * profileDefect κ d := by
      unfold profileRisk
      rw [MeasureTheory.lintegral_map' hinner.aemeasurable hr.aemeasurable]
      rw [lintegral_add_left (hrinner.const_mul _)
        (fun x => (B : ℝ≥0∞) * profileDefect κ d)]
      rw [lintegral_const_mul _ hrinner, lintegral_const]
      simp

end FormalDP
end
