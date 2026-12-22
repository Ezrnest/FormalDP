import FormalDP.Statistics.Models.BinaryExperiment

/-!
# Signs whose mean is a linear predictor

The clipped extension coincides with the desired formula on an open
neighborhood of the closed parameter range |η| ≤ 1/2. All probability
and score identities used on this range are exact.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal RealInnerProductSpace Topology
namespace FormalDP
namespace SignExperiment

def value (b : Bool) : ℝ := if b then 1 else -1

theorem abs_value (b : Bool) : |value b| = 1 := by cases b <;> norm_num [value]

def clip (x : ℝ) := max (-(3/4 : ℝ)) (min (3/4) x)

theorem clip_eq {x : ℝ} (h : |x| ≤ 3/4) : clip x = x := by
  rw [clip, min_eq_right (abs_le.mp h).2, max_eq_right (abs_le.mp h).1]

def success (x : ℝ) : unitInterval :=
  ⟨(1 + clip x) / 2, by
    have hl : -(3/4 : ℝ) ≤ clip x := le_max_left _ _
    have hu : clip x ≤ 3/4 := max_le (by norm_num) (min_le_left _ _)
    constructor <;> linarith⟩

theorem success_eq {x : ℝ} (hx : |x| ≤ 1/2) : (success x : ℝ) = (1 + x) / 2 := by
  change (1 + clip x) / 2 = _
  rw [clip_eq (hx.trans (by norm_num))]

def law (x : ℝ) : Measure Bool := bernoulliMeasure true false (success x)

instance (x : ℝ) : IsProbabilityMeasure (law x) := by unfold law; infer_instance

theorem prob_true {x : ℝ} (hx : |x| ≤ 1/2) : (law x).real {true} = (1 + x) / 2 := by
  rw [law, bernoulliMeasure_real_apply _ (measurableSet_singleton _)]
  simpa using success_eq hx

theorem mean {x : ℝ} (hx : |x| ≤ 1/2) : (∫ b, value b ∂law x) = x := by
  rw [law, integral_bernoulliMeasure, success_eq hx]
  simp [value]
  ring

theorem variance {x : ℝ} (hx : |x| ≤ 1/2) :
    (∫ b, (value b - x)^2 ∂law x) = 1 - x^2 := by
  rw [law, integral_bernoulliMeasure, success_eq hx]
  simp only [value, ↓reduceIte, Bool.false_eq_true, smul_eq_mul]
  ring

theorem information_bounds {x : ℝ} (hx : |x| ≤ 1/2) :
    0 < 1 - x^2 ∧ (1 - x^2)⁻¹ ≤ 4/3 := by
  have ht := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at ht
  have hh : 0 < 1 - x^2 := by linarith
  refine ⟨hh, ?_⟩
  rw [inv_le_iff_one_le_mul₀ hh]
  linarith

variable {p : ℕ} (u : E p) {U : Set (E p)} (hU : ∀ θ ∈ U, |⟪u, θ⟫| ≤ 1/2)

def slope (θ : E p) := (2 / (1 - ⟪u, θ⟫^2)) • u

theorem success_deriv (θ : E p) (h : |⟪u, θ⟫| ≤ 1/2) (b : E p) :
    HasLineDerivAt ℝ (fun x => (success ⟪u, x⟫ : ℝ))
      ((success ⟪u, θ⟫ : ℝ) * (1 - (success ⟪u, θ⟫ : ℝ)) * ⟪slope u θ, b⟫) θ b := by
  have hc : Continuous (fun t : ℝ => |⟪u, θ + t • b⟫|) := by fun_prop
  have hn : ∀ᶠ t : ℝ in 𝓝 0, |⟪u, θ + t • b⟫| < 3/4 :=
    hc.continuousAt.eventually (gt_mem_nhds (by simpa using h.trans_lt (by norm_num :
      (1/2 : ℝ) < 3/4)))
  have he : (fun t : ℝ => (success ⟪u, θ + t • b⟫ : ℝ)) =ᶠ[𝓝 0]
      (fun t => (1 + (⟪u, θ⟫ + t * ⟪u, b⟫)) / 2) := by
    filter_upwards [hn] with t ht
    change (1 + clip ⟪u, θ + t • b⟫) / 2 = _
    rw [clip_eq ht.le, inner_add_right, real_inner_smul_right]
  unfold HasLineDerivAt
  have hd := ((((hasDerivAt_id' (0 : ℝ)).mul_const ⟪u, b⟫).const_add ⟪u, θ⟫).const_add 1).div_const 2
  rw [success_eq h, slope, real_inner_smul_left]
  convert! hd.congr_of_eventuallyEq he using 1
  have hz := (information_bounds h).1.ne'
  field_simp
  ring

def experiment : RegularExperiment U Bool :=
  BinaryExperiment.experiment (fun θ => success ⟪u, θ⟫) (slope u)
    (by change Measurable (fun θ => (1 + clip ⟪u, θ⟫) / 2); unfold clip; fun_prop)
    (by unfold slope; fun_prop) (fun θ hθ => success_deriv u θ (hU θ hθ))

theorem score_eq (θ : E p) (hθ : θ ∈ U) (x : Bool) :
    ((experiment u hU).score θ).toFun x =
      ((value x - ⟪u, θ⟫) / (1 - ⟪u, θ⟫^2)) • u := by
  change (binaryResponse x - (success ⟪u, θ⟫ : ℝ)) • slope u θ = _
  rw [success_eq (hU θ hθ), slope, smul_smul]
  congr 1
  cases x <;> simp only [value, binaryResponse, ↓reduceIte, Bool.false_eq_true] <;> ring

theorem fisher (θ : E p) (hθ : θ ∈ U) :
    operatorMatrix p (fisherInformation ((experiment u hU).score θ)) =
      (1 - ⟪u, θ⟫^2)⁻¹ • directionMatrix u := by
  refine (BinaryExperiment.fisher (success ⟪u, θ⟫) (slope u θ)).trans ?_
  rw [success_eq (hU θ hθ), slope, directionMatrix_smul, smul_smul]
  congr 1
  have hn := (information_bounds (hU θ hθ)).1.ne'
  field_simp
  ring

end SignExperiment
end FormalDP
end
