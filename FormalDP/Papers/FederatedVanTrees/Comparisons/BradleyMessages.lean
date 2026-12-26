import FormalDP.Papers.FederatedVanTrees.Comparisons.BradleyLower
import FormalDP.Papers.FederatedVanTrees.Comparisons.GraphSpectrum
import FormalDP.Papers.FederatedVanTrees.Comparisons.LogisticCriterion

/-!
# Private win proportions for Bradley–Terry comparisons

The criterion uses reciprocal variance bounds for the perturbed win
proportions. They are between two and four times the design weights
in the statement of IV.7. Clients with zero precision are ignored.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
open Directional CenteredCoordinates
namespace ComparisonGraph
variable {p : ℕ} {ι : Type*} [Fintype ι]
local notation "Full" => Matrix (Fin (p+1)) (Fin (p+1)) ℝ
local notation "Small" => Matrix (Fin p) (Fin p) ℝ
open LogisticCriterion

def precision (n : ℕ) (ρ : ℝ) :=
  if 0 < n ∧ 0 < ρ then ((1/4 : ℝ) / n + 1 / (2 * (n : ℝ)^2 * ρ))⁻¹ else 0

theorem precision_bounds (n : ℕ) (ρ : ℝ) :
    2 * weight 1 n ρ ≤ precision n ρ ∧ precision n ρ ≤ 4 * weight 1 n ρ := by
  by_cases h : 0 < n ∧ 0 < ρ
  · rw [precision, weight, ite_eq_left h, ite_eq_left h]
    obtain ⟨hn,hρ⟩ := h
    constructor <;> field_simp <;> nlinarith
  · simp [precision, weight, h]

variable (e : ι → Edge p) (n : ι → ℕ) (ρ : ι → ℝ)

def precisions (i : ι) := precision (n i) (ρ i)

omit [Fintype ι] in
theorem precisions_nonneg (i : ι) : 0 ≤ precisions n ρ i :=
  (mul_nonneg (by norm_num) (weights_nonneg n ρ i)).trans (precision_bounds _ _).1

theorem precision_lower : (reduced e (precisions n ρ) - (2 : ℝ) • reduced e (weights n ρ)).PosSemidef :=
  reduced_mono _ _ fun i => (precision_bounds (n i) (ρ i)).1

theorem precision_upper :
    ((4 : ℝ) • reduced e (weights n ρ) - reduced e (precisions n ρ)).PosSemidef := by
  simp only [reduced, design, Finset.smul_sum, smul_smul, ← Finset.sum_sub_distrib]
  exact Matrix.posSemidef_sum _ fun i _ => by
    rw [← sub_smul]
    exact (directionMatrix_posSemidef _).smul (sub_nonneg.mpr (precision_bounds _ _).2)

theorem precisions_connected (hg : connected e (weights n ρ)) : connected e (precisions n ρ) := by
  apply (connected_iff _ _ (precisions_nonneg n ρ)).mpr
  have hh := (connected_iff _ _ (weights_nonneg n ρ)).mp hg
  simpa only [add_sub_cancel] using (hh.smul (by norm_num : (0 : ℝ) < 2)).add_posSemidef
    (precision_lower e n ρ)

omit [Fintype ι] in
theorem win_moments (θ : E (p+1)) (i : ι) :
    MeanVariance (law e θ i) binaryResponse (logisticMean (θ (e i).1 - θ (e i).2)) (1/4) := by
  let m := logisticMean (θ (e i).1 - θ (e i).2)
  have he : (BinaryExperiment.win (contrast (e i)) θ : ℝ) = m := by
    simp only [BinaryExperiment.win, contrast_inner, m]
  have hm : (∫ y, binaryResponse y ∂law e θ i) = m := by
    rw [law, integral_bernoulliMeasure, he]
    simp [binaryResponse]
  refine ⟨MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable 1 ?_,hm,?_⟩
  · exact Filter.Eventually.of_forall fun y => by cases y <;> norm_num [binaryResponse]
  rw [variance_eq_integral (measurable_of_countable _).aemeasurable, hm,
    law, integral_bernoulliMeasure, he]
  simp only [binaryResponse, ↓reduceIte, Bool.false_eq_true, smul_eq_mul]
  nlinarith [sq_nonneg (m - 1/2)]

def message (i : ι) := release binaryResponse 1 (n i) (ρ i)

omit [Fintype ι] in
theorem private_message (hρ : ∀ i, 0 ≤ ρ i) (i : ι) : IsZCDP (message n ρ i) (ρ i) :=
  private_release _ zero_le_one (by intro x y; cases x <;> cases y <;> norm_num [binaryResponse])
    _ (hρ i)

omit [Fintype ι] in
theorem message_moments (θ : E (p+1)) (i : ι) :
    MeanVariance ((records e n θ i).bind (message n ρ i).kernel)
      (fun z => precisions n ρ i * z 0)
      (precisions n ρ i * logisticMean (θ (e i).1 - θ (e i).2)) (precisions n ρ i) := by
  apply privateAverage_weighted _ 0 (win_moments e θ i)
  by_cases h : 0 < n i ∧ 0 < ρ i
  · exact Or.inr ⟨h.1,h.2,by simp [precisions, precision, h]⟩
  · exact Or.inl (ite_eq_right h)


instance (θ : E (p+1)) (i : ι) : IsProbabilityMeasure (records e n θ i) := by
  unfold records
  infer_instance

local notation "v" => precisions n ρ
local notation "V" => (vector e v ∘ e)

theorem summary_error (hg : connected e (weights n ρ)) (t : E p) :
    (∫⁻ z, ENNReal.ofReal (‖summary V v z - gradientMap V v t‖^2)
      ∂Measure.pi (fun i => (records e n (chart e v t) i).bind (message n ρ i).kernel)) ≤
      ENNReal.ofReal p := by
  let θ := chart e v t
  let P := fun i => (records e n θ i).bind (message n ρ i).kernel
  have he := summary_risk P V v (fun i => logisticMean (θ (e i).1 - θ (e i).2))
    (message_moments e n ρ θ)
  rw [whitened e v (precisions_nonneg n ρ) (precisions_connected e n ρ hg),
    Matrix.trace_one, Fintype.card_fin] at he
  simp only [gradientMap, Function.comp_apply, vector_inner]
  exact he

theorem precision_gap {l : ℝ} (hl : (reduced e (weights n ρ) - l • (1 : Small)).PosSemidef) :
    (reduced e v - (2 * l) • (1 : Small)).PosSemidef := by
  have hu := (precision_lower e n ρ).add (hl.smul (by norm_num : (0 : ℝ) ≤ 2))
  rwa [smul_sub, smul_smul, sub_add_sub_cancel] at hu

end ComparisonGraph
end FormalDP
end
