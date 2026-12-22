import FormalDP.Probability.UniformInterval
import FormalDP.Probability.TotalVariation
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Algebra.Order.Group.Pointwise.Interval

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology Interval
namespace FormalDP

def intervalTranslationUniformInterval (θ b : ℝ) : Set ℝ := Set.Icc (θ - b / 2) (θ + b / 2)

lemma intervalTranslation_uniformLocationLaw_eq_smul_restrict (θ b : ℝ) (hb : 0 < b) :
    uniformLocationLaw θ b =
      ENNReal.ofReal (b⁻¹) • volume.restrict (intervalTranslationUniformInterval θ b) := by
  ext A hA
  rw [uniformLocationLaw, Measure.map_apply (by fun_prop) hA,
    uniformHalfLaw, Measure.restrict_apply (hA.preimage (by fun_prop)),
    Measure.smul_apply, Measure.restrict_apply hA]
  let g : ℝ → ℝ := fun z => b * z
  let t : ℝ → ℝ := fun x => x + θ
  let I : ℝ → Set ℝ := fun _ => Set.Icc (-(1 / 2 : ℝ)) (1 / 2)
  let J : Set ℝ := Set.Icc (-b / 2) (b / 2)
  have hgi : g '' (I 0) = J := by
    dsimp [g, I, J]
    rw [show (fun z : ℝ => b * z) = (fun z => b * z + 0) by ring_nf,
      Set.image_affine_Icc' hb]
    congr 1 <;> ring_nf
  have htj : t '' J = intervalTranslationUniformInterval θ b := by
    dsimp [t, J, intervalTranslationUniformInterval]
    rw [Set.image_add_const_Icc]
    congr 1 <;> ring_nf
  have hginj : Function.Injective g := by
    intro x y hxy
    dsimp [g] at hxy
    exact (mul_left_cancel₀ hb.ne' hxy)
  have hset : (fun z : ℝ => θ + b * z) ⁻¹' A ∩ I 0 =
      g ⁻¹' (t ⁻¹' A ∩ g '' I 0) := by
    ext z
    constructor
    · intro hz
      refine ⟨?_, ⟨z, hz.2, rfl⟩⟩
      dsimp [g, t]
      simpa [add_comm] using hz.1
    · rintro ⟨hzA, ⟨y, hyI, hyz⟩⟩
      have hyz' : y = z := hginj hyz
      subst y
      refine ⟨?_, hyI⟩
      dsimp [g, t] at hzA
      simpa [add_comm, add_left_comm, add_assoc] using hzA
  rw [hset, Real.volume_preimage_mul_left hb.ne' (t ⁻¹' A ∩ g '' I 0)]
  have htinj : Function.Injective t := by
    intro x y hxy
    dsimp [t] at hxy
    linarith
  have hB : t ⁻¹' A ∩ g '' I 0 = t ⁻¹' (A ∩ intervalTranslationUniformInterval θ b) := by
    rw [hgi, ← htj, preimage_inter, preimage_image_eq _ htinj]
  rw [hB, measure_preimage_add_right volume θ]
  rw [smul_eq_mul, abs_of_pos (inv_pos.mpr hb)]

lemma intervalTranslation_uniformLocationLaw_event_le_of_le
    (θ η b : ℝ) (hb : 0 < b) (hθ : θ ≤ η) {A : Set ℝ} (hA : MeasurableSet A) :
    uniformLocationLaw θ b A ≤ uniformLocationLaw η b A +
      ENNReal.ofReal ((η - θ) / b) := by
  have hs : volume.restrict (intervalTranslationUniformInterval θ b) ≤
      volume.restrict (intervalTranslationUniformInterval η b) +
        volume.restrict (Set.Icc (θ - b / 2) (η - b / 2)) := by
    apply le_trans (Measure.restrict_mono ?_ le_rfl) (Measure.restrict_union_le _ _)
    intro x hx
    by_cases hx' : x ∈ intervalTranslationUniformInterval η b
    · exact Or.inl hx'
    · right
      have hx'' : ¬(η - b / 2 ≤ x ∧ x ≤ η + b / 2) := by
        simpa [intervalTranslationUniformInterval, Set.mem_Icc] using hx'
      rcases not_and_or.mp hx'' with hxlt | hxgt
      · exact ⟨hx.1, le_of_not_ge hxlt⟩
      · exfalso
        linarith [hx.2]
  have hsA := Measure.le_iff.mp hs A hA
  rw [Measure.restrict_apply hA, Measure.add_apply, Measure.restrict_apply hA,
    Measure.restrict_apply hA] at hsA
  rw [intervalTranslation_uniformLocationLaw_eq_smul_restrict θ b hb,
    intervalTranslation_uniformLocationLaw_eq_smul_restrict η b hb]
  simp only [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hA]
  have hsA' := mul_le_mul_right hsA (ENNReal.ofReal (b⁻¹))
  have hsliver : volume (Set.Icc (θ - b / 2) (η - b / 2)) =
      ENNReal.ofReal (η - θ) := by
    rw [Real.volume_Icc]
    congr 1
    ring
  have hcalc : ENNReal.ofReal (b⁻¹) *
      volume (Set.Icc (θ - b / 2) (η - b / 2)) =
      ENNReal.ofReal ((η - θ) / b) := by
    rw [hsliver, ← ENNReal.ofReal_mul (inv_nonneg.mpr hb.le)]
    congr 1
    field_simp
  have hAset : volume (A ∩ Set.Icc (θ - b / 2) (η - b / 2)) ≤
      volume (Set.Icc (θ - b / 2) (η - b / 2)) :=
    measure_mono inter_subset_right
  calc
    ENNReal.ofReal (b⁻¹) * volume (A ∩ intervalTranslationUniformInterval θ b) ≤
        ENNReal.ofReal (b⁻¹) * volume (A ∩ intervalTranslationUniformInterval η b) +
          ENNReal.ofReal (b⁻¹) * volume (A ∩ Set.Icc (θ - b / 2) (η - b / 2)) := by
      simpa only [mul_add] using hsA'
    _ ≤ ENNReal.ofReal (b⁻¹) * volume (A ∩ intervalTranslationUniformInterval η b) +
          ENNReal.ofReal (b⁻¹) * volume (Set.Icc (θ - b / 2) (η - b / 2)) := by
      have hmul : ENNReal.ofReal (b⁻¹) * volume
          (A ∩ Set.Icc (θ - b / 2) (η - b / 2)) ≤
          ENNReal.ofReal (b⁻¹) * volume (Set.Icc (θ - b / 2) (η - b / 2)) :=
        mul_le_mul_right hAset _
      exact add_le_add_right hmul _
    _ = ENNReal.ofReal (b⁻¹) * volume (A ∩ intervalTranslationUniformInterval η b) +
          ENNReal.ofReal ((η - θ) / b) := by rw [hcalc]


lemma intervalTranslation_uniformLocationLaw_event_le_of_ge
    (θ η b : ℝ) (hb : 0 < b) (hθ : η ≤ θ) {A : Set ℝ} (hA : MeasurableSet A) :
    uniformLocationLaw θ b A ≤ uniformLocationLaw η b A +
      ENNReal.ofReal ((θ - η) / b) := by
  have hs : volume.restrict (intervalTranslationUniformInterval θ b) ≤
      volume.restrict (intervalTranslationUniformInterval η b) +
        volume.restrict (Set.Icc (η + b / 2) (θ + b / 2)) := by
    apply le_trans (Measure.restrict_mono ?_ le_rfl) (Measure.restrict_union_le _ _)
    intro x hx
    by_cases hx' : x ∈ intervalTranslationUniformInterval η b
    · exact Or.inl hx'
    · right
      have hx'' : ¬(η - b / 2 ≤ x ∧ x ≤ η + b / 2) := by
        simpa [intervalTranslationUniformInterval, Set.mem_Icc] using hx'
      rcases not_and_or.mp hx'' with hxlt | hxgt
      · exfalso
        linarith [hx.1]
      · exact ⟨le_of_not_ge hxgt, hx.2⟩
  have hsA := Measure.le_iff.mp hs A hA
  rw [Measure.restrict_apply hA, Measure.add_apply, Measure.restrict_apply hA,
    Measure.restrict_apply hA] at hsA
  rw [intervalTranslation_uniformLocationLaw_eq_smul_restrict θ b hb,
    intervalTranslation_uniformLocationLaw_eq_smul_restrict η b hb]
  simp only [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hA]
  have hsA' := mul_le_mul_right hsA (ENNReal.ofReal (b⁻¹))
  have hsliver : volume (Set.Icc (η + b / 2) (θ + b / 2)) =
      ENNReal.ofReal (θ - η) := by
    rw [Real.volume_Icc]
    congr 1
    ring
  have hcalc : ENNReal.ofReal (b⁻¹) *
      volume (Set.Icc (η + b / 2) (θ + b / 2)) =
      ENNReal.ofReal ((θ - η) / b) := by
    rw [hsliver, ← ENNReal.ofReal_mul (inv_nonneg.mpr hb.le)]
    congr 1
    field_simp
  have hAset : volume (A ∩ Set.Icc (η + b / 2) (θ + b / 2)) ≤
      volume (Set.Icc (η + b / 2) (θ + b / 2)) :=
    measure_mono inter_subset_right
  calc
    ENNReal.ofReal (b⁻¹) * volume (A ∩ intervalTranslationUniformInterval θ b) ≤
        ENNReal.ofReal (b⁻¹) * volume (A ∩ intervalTranslationUniformInterval η b) +
          ENNReal.ofReal (b⁻¹) * volume (A ∩ Set.Icc (η + b / 2) (θ + b / 2)) := by
      simpa only [mul_add] using hsA'
    _ ≤ ENNReal.ofReal (b⁻¹) * volume (A ∩ intervalTranslationUniformInterval η b) +
          ENNReal.ofReal (b⁻¹) * volume (Set.Icc (η + b / 2) (θ + b / 2)) := by
      have hmul : ENNReal.ofReal (b⁻¹) * volume
          (A ∩ Set.Icc (η + b / 2) (θ + b / 2)) ≤
          ENNReal.ofReal (b⁻¹) * volume (Set.Icc (η + b / 2) (θ + b / 2)) :=
        mul_le_mul_right hAset _
      exact add_le_add_right hmul _
    _ = ENNReal.ofReal (b⁻¹) * volume (A ∩ intervalTranslationUniformInterval η b) +
          ENNReal.ofReal ((θ - η) / b) := by rw [hcalc]

lemma intervalTranslation_uniformLocationLaw_event_le
    (θ η b : ℝ) (hb : 0 < b) {A : Set ℝ} (hA : MeasurableSet A) :
    uniformLocationLaw θ b A ≤ uniformLocationLaw η b A +
      ENNReal.ofReal (|θ - η| / b) := by
  rcases le_total θ η with hθ | hθ
  · simpa [abs_of_nonpos (sub_nonpos.mpr hθ)] using
      intervalTranslation_uniformLocationLaw_event_le_of_le θ η b hb hθ hA
  · simpa [abs_of_nonneg (sub_nonneg.mpr hθ)] using
      intervalTranslation_uniformLocationLaw_event_le_of_ge θ η b hb hθ hA


lemma intervalTranslation_uniformLocationLaw_event_abs_le
    (θ η b : ℝ) (hb : 0 < b) {A : Set ℝ} (hA : MeasurableSet A) :
    |(uniformLocationLaw θ b).real A - (uniformLocationLaw η b).real A| ≤
      |θ - η| / b := by
  have htopθ : uniformLocationLaw θ b A ≠ ∞ := measure_ne_top _ _
  have htopη : uniformLocationLaw η b A ≠ ∞ := measure_ne_top _ _
  have hratio : 0 ≤ |θ - η| / b := div_nonneg (abs_nonneg _) hb.le
  have hplus : uniformLocationLaw η b A + ENNReal.ofReal (|θ - η| / b) ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨htopη, ENNReal.ofReal_ne_top⟩
  have hforward := intervalTranslation_uniformLocationLaw_event_le θ η b hb hA
  have hbackward := intervalTranslation_uniformLocationLaw_event_le η θ b hb hA
  have hforward' := ENNReal.toReal_mono hplus hforward
  have hbackward' := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨htopθ, ENNReal.ofReal_ne_top⟩) hbackward
  rw [ENNReal.toReal_add htopη ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hratio] at hforward'
  have hratio' : 0 ≤ |η - θ| / b := div_nonneg (abs_nonneg _) hb.le
  rw [ENNReal.toReal_add htopθ ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hratio'] at hbackward'
  have habsEq : |η - θ| / b = |θ - η| / b := by rw [abs_sub_comm]
  rw [habsEq] at hbackward'
  have habs : |(uniformLocationLaw θ b A).toReal -
      (uniformLocationLaw η b A).toReal| ≤ |θ - η| / b := by
    rw [abs_le]
    constructor <;> linarith [hforward', hbackward']
  simpa [measureReal_def, abs_sub_comm] using habs

/-- Translating the centered actual uniform law gives the corresponding
location law. -/
theorem uniformLocationLaw_shift_map_add (T a : ℝ) :
    (uniformLocationLaw 0 (2 * T)).map (fun x => x + a) =
      uniformLocationLaw a (2 * T) := by
  rw [uniformLocationLaw, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext z
  dsimp
  ring

/-- A shifted actual uniform interval law has TV at most its relative shift.
The event supremum is the definition of `probabilityTV`, so this is an
actual measurable-event bound. -/
theorem uniformLocationLaw_probabilityTV_shift_le
    (T a : ℝ) (hT : 0 < T) :
    probabilityTV (uniformLocationLaw 0 (2 * T))
        (uniformLocationLaw a (2 * T)) ≤
      ENNReal.ofReal (|a| / (2 * T)) := by
  apply iSup_le
  intro A
  apply iSup_le
  intro hA
  have hshift := intervalTranslation_uniformLocationLaw_event_abs_le 0 a (2 * T)
    (by positivity) hA
  exact ENNReal.ofReal_le_ofReal (by simpa [abs_sub_comm] using hshift)

/-- The same TV bound clipped by the universal probability-TV bound one. -/
theorem uniformLocationLaw_probabilityTV_shift_le_min
    (T a : ℝ) (hT : 0 < T) :
    probabilityTV (uniformLocationLaw 0 (2 * T))
        (uniformLocationLaw a (2 * T)) ≤
      ENNReal.ofReal (min 1 (|a| / (2 * T))) := by
  by_cases hsmall : |a| / (2 * T) ≤ 1
  · simpa [min_eq_right hsmall] using
      uniformLocationLaw_probabilityTV_shift_le T a hT
  · have hbig : (1 : ℝ) ≤ |a| / (2 * T) := le_of_not_ge hsmall
    have htv := probabilityTV_le_one
      (uniformLocationLaw 0 (2 * T)) (uniformLocationLaw a (2 * T))
    have hmin : min 1 (|a| / (2 * T)) = 1 := min_eq_left hbig
    rw [hmin]
    simpa using htv

/-- For every fixed translation, the TV distance of uniform interval laws
vanishes as the interval radius tends to infinity. -/
theorem uniformLocationLaw_probabilityTV_shift_tendsto_zero (a : ℝ) :
    Tendsto (fun T : ℝ => probabilityTV (uniformLocationLaw 0 (2 * T))
      (uniformLocationLaw a (2 * T))) atTop (𝓝 0) := by
  have hbound : ∀ᶠ T : ℝ in atTop,
      probabilityTV (uniformLocationLaw 0 (2 * T))
        (uniformLocationLaw a (2 * T)) ≤ ENNReal.ofReal (|a| / (2 * T)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact uniformLocationLaw_probabilityTV_shift_le T a hT
  have hratio : Tendsto (fun T : ℝ => |a| / (2 * T)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun T : ℝ => T⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have hconst : Tendsto (fun _ : ℝ => |a| / 2) atTop (𝓝 (|a| / 2)) :=
      tendsto_const_nhds
    have hmul := hconst.mul hinv
    convert hmul using 1
    · funext T
      ring
    · ring_nf
  have hof : Tendsto (fun T : ℝ => ENNReal.ofReal (|a| / (2 * T))) atTop
      (𝓝 (ENNReal.ofReal 0)) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp hratio
  rw [ENNReal.ofReal_zero] at hof
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hof
    (Filter.Eventually.of_forall fun _ => bot_le) hbound

end FormalDP
