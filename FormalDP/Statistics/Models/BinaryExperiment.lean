import FormalDP.Statistics.Models.LogisticRegression
import FormalDP.Statistics.DensityModels.RegularSubmodel

/-!
# Binary response experiments

The sample space is Bool, with true representing success. A success
probability and its directional derivative determine the complete score
and its rank-one Fisher information.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
variable {p : ℕ}

/-- The outer product of a direction in real Euclidean coordinates. -/
def directionMatrix (u : E p) : Matrix (Fin p) (Fin p) ℝ := Matrix.vecMulVec u.ofLp u.ofLp

theorem directionMatrix_apply (u : E p) (i j : Fin p) :
    directionMatrix u i j = u i * u j := rfl

theorem directionMatrix_smul (c : ℝ) (u : E p) :
    directionMatrix (c • u) = c^2 • directionMatrix u := by
  ext i j
  simp only [directionMatrix_apply, PiLp.smul_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem directionMatrix_posSemidef (u : E p) : (directionMatrix u).PosSemidef := by
  simpa [directionMatrix] using Matrix.posSemidef_vecMulVec_self_star u.ofLp

theorem directionMatrix_trace (u : E p) : (directionMatrix u).trace = ‖u‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [Matrix.trace, Matrix.diag, directionMatrix_apply, sq]

namespace BinaryExperiment

def mass (a : unitInterval) (y : Bool) : ℝ≥0 :=
  if y then unitInterval.toNNReal a else unitInterval.toNNReal (unitInterval.symm a)

theorem mass_law (a : unitInterval) :
    Measure.count.withDensity (fun y => (mass a y : ℝ≥0∞)) = bernoulliMeasure true false a := by
  apply Measure.ext_of_singleton
  intro b
  rw [withDensity_apply _ (measurableSet_singleton _), lintegral_singleton,
    Measure.count_singleton, bernoulliMeasure_apply _ (measurableSet_singleton _)]
  cases b <;> simp [mass]

def score (a : unitInterval) (v : E p) : Score (bernoulliMeasure true false a) p where
  toFun y := (binaryResponse y - a) • v
  memLp := by
    refine MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable
      (max ‖((1 : ℝ) - a) • v‖ ‖((0 : ℝ) - a) • v‖) ?_
    filter_upwards [] with y
    cases y
    · exact le_max_right _ _
    · exact le_max_left _ _
  centered := by
    rw [integral_bernoulliMeasure]
    simp only [binaryResponse, ↓reduceIte, Bool.false_eq_true, smul_smul, ← add_smul]
    ring_nf
    exact zero_smul _ _

theorem fisher (a : unitInterval) (v : E p) :
    operatorMatrix p (fisherInformation (score a v)) =
      ((a : ℝ) * (1 - (a : ℝ))) • directionMatrix v := by
  ext i j
  rw [← secondMoment_score, secondMoment_matrix_apply, integral_bernoulliMeasure,
    Matrix.smul_apply, directionMatrix_apply]
  simp only [score, binaryResponse, ↓reduceIte, Bool.false_eq_true, PiLp.smul_apply, smul_eq_mul]
  ring

variable {U : Set (E p)} (a : E p → unitInterval) (v : E p → E p)
    (ha : Measurable (fun θ => (a θ : ℝ))) (hv : Measurable v)
    (hd : ∀ θ ∈ U, ∀ b, HasLineDerivAt ℝ (fun x => (a x : ℝ))
      ((a θ : ℝ) * (1 - (a θ : ℝ)) * ⟪v θ, b⟫) θ b)

include ha in
theorem mass_measurable : Measurable (fun z : E p × Bool => mass (a z.1) z.2) := by
  apply measurable_coe_nnreal_real_iff.mp
  simp only [mass, apply_ite NNReal.toReal, unitInterval.coe_toNNReal,
    unitInterval.coe_symm_eq]
  exact Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const)
    (ha.comp measurable_fst) (measurable_const.sub (ha.comp measurable_fst))

include hd in
theorem mass_deriv (θ : E p) (hθ : θ ∈ U) (y : Bool) (b : E p) :
    HasLineDerivAt ℝ (fun x => (mass (a x) y : ℝ))
      ((mass (a θ) y : ℝ) * ⟪(score (a θ) (v θ)).toFun y, b⟫) θ b := by
  have h := hd θ hθ b
  unfold HasLineDerivAt at *
  cases y
  · simp only [mass, score, binaryResponse, Bool.false_eq_true, ↓reduceIte,
      unitInterval.coe_toNNReal, unitInterval.coe_symm_eq, real_inner_smul_left]
    convert! h.const_sub 1 using 1
    ring
  · simp only [mass, score, binaryResponse, ↓reduceIte, unitInterval.coe_toNNReal,
      real_inner_smul_left]
    convert! h using 1
    ring

def experiment : RegularExperiment U Bool where
  ref := Measure.count
  law := ⟨fun θ => bernoulliMeasure true false (a θ),
    measurable_of_density (ν := Measure.count) _ (fun θ => mass (a θ))
      (mass_measurable a ha) (fun θ => mass_law (a θ))⟩
  markov := ⟨fun θ => (inferInstance : IsProbabilityMeasure (bernoulliMeasure true false (a θ)))⟩
  score θ := score (a θ) (v θ)
  measurable_score := ((measurable_of_countable binaryResponse).comp measurable_snd |>.sub
    (ha.comp measurable_fst)).smul (hv.comp measurable_fst)
  density θ := mass (a θ)
  measurable_density := mass_measurable a ha
  withDensity θ := mass_law (a θ)
  deriv := mass_deriv a v hd

/-- The probability of an oriented win in the Bradley–Terry model. -/
def win (u θ : E p) : unitInterval :=
  ⟨logisticMean ⟪u, θ⟫, logisticMean_mem_Icc _⟩

theorem logistic_deriv (x : ℝ) :
    HasDerivAt logisticMean (logisticMean x * (1 - logisticMean x)) x := by
  have he := Real.hasDerivAt_exp x
  convert! he.div (he.const_add 1) (by positivity) using 1
  unfold logisticMean
  field_simp

theorem win_deriv (u θ b : E p) :
    HasLineDerivAt ℝ (fun x => (win u x : ℝ))
      ((win u θ : ℝ) * (1 - (win u θ : ℝ)) * ⟪u, b⟫) θ b := by
  have h := (logistic_deriv ⟪u, θ⟫).comp_hasFDerivAt θ
    (innerSL ℝ u).hasFDerivAt
  exact h.hasLineDerivAt b

def logistic (u : E p) (U : Set (E p)) : RegularExperiment U Bool :=
  experiment (win u) (fun _ => u)
    (logisticMean_continuous.measurable.comp (innerSL ℝ u).continuous.measurable)
    measurable_const (fun θ _ => win_deriv u θ)

theorem logistic_fisher (u : E p) (U : Set (E p)) (θ) :
    operatorMatrix p (fisherInformation ((logistic u U).score θ)) =
      (logisticMean ⟪u, θ⟫ * (1 - logisticMean ⟪u, θ⟫)) • directionMatrix u :=
  fisher (win u θ) u

end BinaryExperiment
end FormalDP
end
