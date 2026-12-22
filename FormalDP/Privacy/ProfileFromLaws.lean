import FormalDP.Privacy.ProfileTV

/-! Constructing a Borel profile kernel from unbundled probability laws.
The profile inequality itself supplies the missing event measurability. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
namespace FormalDP
variable {E Z : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [MeasurableSpace Z]

/-- The profile modulus holds for a family of laws before any kernel or
measurability certificate has been constructed. -/
theorem profileLaws_probabilityTV_le {κ : ℝ} (law : E → ProbabilityMeasure Z)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hp : ∀ x y : E, ∀ A : Set Z, MeasurableSet A →
      (law x : Measure Z) A ≤ profileFactor κ (dist x y) * (law y : Measure Z) A +
        profileDefect κ (dist x y)) (x y : E) :
    probabilityTV (law x : Measure Z) (law y : Measure Z) ≤
      ENNReal.ofReal (dpProfileOmega κ (dist x y)) := by
  have hf : 1 ≤ profileFactor κ (dist x y) := by
    unfold profileFactor
    simpa only [ENNReal.ofReal_one] using
      ENNReal.ofReal_le_ofReal (Real.one_le_exp (mul_nonneg hκ dist_nonneg))
  have ht := probabilityTV_le_of_event_affine
    (law x : Measure Z) (law y : Measure Z)
    (profileFactor κ (dist x y)) (profileDefect κ (dist x y)) hf
    ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    (hp x y) (fun A hA => by simpa [dist_comm] using hp y x A hA)
  have hd := dpProfileDelta_nonneg hκ hκ1 (dist_nonneg (x := x) (y := y))
  have hphi : probabilityTV (law x : Measure Z) (law y : Measure Z) ≤
      ENNReal.ofReal (dpProfilePhi κ (dist x y)) := by
    simpa [profileFactor, profileDefect,
      ENNReal.toReal_ofReal (Real.exp_pos (κ * dist x y)).le,
      ENNReal.toReal_ofReal hd,
      dpProfile_factor_sub_one_add_delta hκ hκ1 dist_nonneg] using ht
  rw [dpProfileOmega, ENNReal.ofReal_min]
  exact le_min (by simpa using probabilityTV_le_one (law x : Measure Z) (law y : Measure Z)) hphi

/-- Every event probability is continuous for an unbundled profile-law family. -/
theorem profileLaws_continuous_event {κ : ℝ} (law : E → ProbabilityMeasure Z)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hp : ∀ x y : E, ∀ A : Set Z, MeasurableSet A →
      (law x : Measure Z) A ≤ profileFactor κ (dist x y) * (law y : Measure Z) A +
        profileDefect κ (dist x y)) (A : Set Z) (hA : MeasurableSet A) :
    Continuous (fun x : E => (law x : Measure Z) A) := by
  have hr : Continuous (fun x : E => (law x : Measure Z).real A) := by
    apply continuous_iff_continuousAt.2
    intro x
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have hdist : Tendsto (fun y : E => dist y x) (𝓝 x) (𝓝 0) := by
      simpa using (continuous_id.dist (continuous_const (y := x))).tendsto x
    have hΩ : Tendsto (fun y : E => dpProfileOmega κ (dist y x)) (𝓝 x) (𝓝 0) := by
      simpa [Function.comp_def, dpProfileOmega, dpProfilePhi_zero] using
        ((dpProfileOmega_continuous κ).tendsto 0).comp hdist
    have hb (y : E) : |(law y : Measure Z).real A - (law x : Measure Z).real A| ≤
        dpProfileOmega κ (dist y x) := by
      have hh := (probabilityTV_event_le (law y : Measure Z) (law x : Measure Z) A hA).trans
        (profileLaws_probabilityTV_le law hκ hκ1 hp y x)
      have hnn := dpProfileOmega_nonneg hκ (dist_nonneg (x := y) (y := x))
      exact (ENNReal.ofReal_le_ofReal_iff hnn).mp hh
    simpa only [Real.norm_eq_abs] using squeeze_zero'
      (Eventually.of_forall (fun y : E => abs_nonneg ((law y : Measure Z).real A - (law x : Measure Z).real A)))
      (Eventually.of_forall hb) hΩ
  have h : Continuous (fun x : E => ENNReal.ofReal ((law x : Measure Z).real A)) :=
    ENNReal.continuous_ofReal.comp hr
  have heq (x : E) : ENNReal.ofReal ((law x : Measure Z).real A) = (law x : Measure Z) A :=
    ENNReal.ofReal_toReal (measure_ne_top _ _)
  simpa only [heq] using h

/-- A profile-law family on a Borel input space automatically forms a Markov
kernel. No measurable extension is supplied as an assumption. -/
def ProfileKernel.ofLaws [BorelSpace E] {κ : ℝ} (law : E → ProbabilityMeasure Z)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hp : ∀ x y : E, ∀ A : Set Z, MeasurableSet A →
      (law x : Measure Z) A ≤ profileFactor κ (dist x y) * (law y : Measure Z) A +
        profileDefect κ (dist x y)) : ProfileKernel κ E Z where
  kernel := { toFun := fun x => (law x : Measure Z)
              measurable' := Measure.measurable_of_measurable_coe _
                (fun A hA => (profileLaws_continuous_event law hκ hκ1 hp A hA).measurable) }
  markov := ⟨fun x => by change IsProbabilityMeasure (law x : Measure Z); infer_instance⟩
  profile := hp

@[simp] theorem ProfileKernel.ofLaws_kernel_apply [BorelSpace E] {κ : ℝ}
    (law : E → ProbabilityMeasure Z) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hp : ∀ x y : E, ∀ A : Set Z, MeasurableSet A →
      (law x : Measure Z) A ≤ profileFactor κ (dist x y) * (law y : Measure Z) A +
        profileDefect κ (dist x y)) (x : E) :
    (ProfileKernel.ofLaws law hκ hκ1 hp).kernel x = (law x : Measure Z) := rfl
end FormalDP
