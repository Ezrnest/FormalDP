import FormalDP.Probability.UniformInterval
import FormalDP.Probability.Kernels
import FormalDP.Privacy.ApproximateDP
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Algebra.Order.Group.Pointwise.Interval

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace FormalDP

def uniformLocationInterval (θ b : ℝ) : Set ℝ := Set.Icc (θ - b / 2) (θ + b / 2)

lemma uniformLocationLaw_eq_smul_restrict (θ b : ℝ) (hb : 0 < b) :
    uniformLocationLaw θ b =
      ENNReal.ofReal (b⁻¹) • volume.restrict (uniformLocationInterval θ b) := by
  ext A hA
  rw [uniformLocationLaw, Measure.map_apply (by fun_prop) hA,
    uniformHalfLaw, Measure.restrict_apply (hA.preimage (by fun_prop)),
    Measure.smul_apply, Measure.restrict_apply hA]
  let g : ℝ → ℝ := fun z => b * z
  let t : ℝ → ℝ := fun x => x + θ
  let I : Set ℝ := Set.Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ)
  let J : Set ℝ := Set.Icc (-b / 2) (b / 2)
  have hgi : g '' I = J := by
    dsimp [g, I, J]
    rw [show (fun z : ℝ => b * z) = (fun z => b * z + 0) by ring_nf,
      Set.image_affine_Icc' hb]
    congr 1 <;> ring_nf
  have htj : t '' J = uniformLocationInterval θ b := by
    dsimp [t, J, uniformLocationInterval]
    rw [Set.image_add_const_Icc]
    congr 1 <;> ring_nf
  have hginj : Function.Injective g := by
    intro x y hxy
    dsimp [g] at hxy
    exact (mul_left_cancel₀ hb.ne' hxy)
  have hset : (fun z : ℝ => θ + b * z) ⁻¹' A ∩ I =
      g ⁻¹' (t ⁻¹' A ∩ g '' I) := by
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
  rw [hset, Real.volume_preimage_mul_left hb.ne' (t ⁻¹' A ∩ g '' I)]
  have htinj : Function.Injective t := by
    intro x y hxy
    dsimp [t] at hxy
    linarith
  have hB : t ⁻¹' A ∩ g '' I = t ⁻¹' (A ∩ uniformLocationInterval θ b) := by
    rw [hgi, ← htj, preimage_inter, preimage_image_eq _ htinj]
  rw [hB, measure_preimage_add_right volume θ]
  rw [smul_eq_mul, abs_of_pos (inv_pos.mpr hb)]


lemma restrict_interval_shift_le (θ η b : ℝ) (hθ : θ ≤ η) :
    volume.restrict (uniformLocationInterval θ b) ≤
      volume.restrict (uniformLocationInterval η b) +
        volume.restrict (Set.Icc (θ - b / 2) (η - b / 2)) := by
  apply le_trans (Measure.restrict_mono ?_ le_rfl) (Measure.restrict_union_le _ _)
  intro x hx
  by_cases hx' : x ∈ uniformLocationInterval η b
  · exact Or.inl hx'
  · right
    have hx' : ¬(η - b / 2 ≤ x ∧ x ≤ η + b / 2) := by
      simpa [uniformLocationInterval, Set.mem_Icc] using hx'
    rcases not_and_or.mp hx' with hxlt | hxgt
    · exact ⟨hx.1, le_of_not_ge hxlt⟩
    · exfalso
      linarith [hx.2]

lemma uniformLocationLaw_event_le_of_le (θ η b : ℝ) (hb : 0 < b) (hθ : θ ≤ η)
    {A : Set ℝ} (hA : MeasurableSet A) :
    uniformLocationLaw θ b A ≤ uniformLocationLaw η b A +
      ENNReal.ofReal ((η - θ) / b) := by
  have hs := restrict_interval_shift_le θ η b hθ
  have hsA := Measure.le_iff.mp hs A hA
  rw [Measure.restrict_apply hA, Measure.add_apply, Measure.restrict_apply hA,
    Measure.restrict_apply hA] at hsA
  rw [uniformLocationLaw_eq_smul_restrict θ b hb,
    uniformLocationLaw_eq_smul_restrict η b hb]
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
    ENNReal.ofReal (b⁻¹) * volume (A ∩ uniformLocationInterval θ b) ≤
        ENNReal.ofReal (b⁻¹) * volume (A ∩ uniformLocationInterval η b) +
          ENNReal.ofReal (b⁻¹) * volume (A ∩ Set.Icc (θ - b / 2) (η - b / 2)) := by
      simpa only [mul_add] using hsA'
    _ ≤ ENNReal.ofReal (b⁻¹) * volume (A ∩ uniformLocationInterval η b) +
          ENNReal.ofReal (b⁻¹) * volume (Set.Icc (θ - b / 2) (η - b / 2)) := by
      have hmul : ENNReal.ofReal (b⁻¹) * volume
          (A ∩ Set.Icc (θ - b / 2) (η - b / 2)) ≤
          ENNReal.ofReal (b⁻¹) * volume (Set.Icc (θ - b / 2) (η - b / 2)) :=
        mul_le_mul_right hAset _
      exact add_le_add_right hmul _
    _ = ENNReal.ofReal (b⁻¹) * volume (A ∩ uniformLocationInterval η b) +
          ENNReal.ofReal ((η - θ) / b) := by rw [hcalc]

lemma restrict_interval_shift_le_of_ge (θ η b : ℝ) (hθ : η ≤ θ) :
    volume.restrict (uniformLocationInterval θ b) ≤
      volume.restrict (uniformLocationInterval η b) +
        volume.restrict (Set.Icc (η + b / 2) (θ + b / 2)) := by
  apply le_trans (Measure.restrict_mono ?_ le_rfl) (Measure.restrict_union_le _ _)
  intro x hx
  by_cases hx' : x ∈ uniformLocationInterval η b
  · exact Or.inl hx'
  · right
    have hx' : ¬(η - b / 2 ≤ x ∧ x ≤ η + b / 2) := by
      simpa [uniformLocationInterval, Set.mem_Icc] using hx'
    rcases not_and_or.mp hx' with hxlt | hxgt
    · exfalso
      linarith [hx.1]
    · exact ⟨le_of_not_ge hxgt, hx.2⟩

lemma uniformLocationLaw_event_le_of_ge (θ η b : ℝ) (hb : 0 < b) (hθ : η ≤ θ)
    {A : Set ℝ} (hA : MeasurableSet A) :
    uniformLocationLaw θ b A ≤ uniformLocationLaw η b A +
      ENNReal.ofReal ((θ - η) / b) := by
  have hs := restrict_interval_shift_le_of_ge θ η b hθ
  have hsA := Measure.le_iff.mp hs A hA
  rw [Measure.restrict_apply hA, Measure.add_apply, Measure.restrict_apply hA,
    Measure.restrict_apply hA] at hsA
  rw [uniformLocationLaw_eq_smul_restrict θ b hb,
    uniformLocationLaw_eq_smul_restrict η b hb]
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
    ENNReal.ofReal (b⁻¹) * volume (A ∩ uniformLocationInterval θ b) ≤
        ENNReal.ofReal (b⁻¹) * volume (A ∩ uniformLocationInterval η b) +
          ENNReal.ofReal (b⁻¹) * volume (A ∩ Set.Icc (η + b / 2) (θ + b / 2)) := by
      simpa only [mul_add] using hsA'
    _ ≤ ENNReal.ofReal (b⁻¹) * volume (A ∩ uniformLocationInterval η b) +
          ENNReal.ofReal (b⁻¹) * volume (Set.Icc (η + b / 2) (θ + b / 2)) := by
      have hmul : ENNReal.ofReal (b⁻¹) * volume
          (A ∩ Set.Icc (η + b / 2) (θ + b / 2)) ≤
          ENNReal.ofReal (b⁻¹) * volume (Set.Icc (η + b / 2) (θ + b / 2)) :=
        mul_le_mul_right hAset _
      exact add_le_add_right hmul _
    _ = ENNReal.ofReal (b⁻¹) * volume (A ∩ uniformLocationInterval η b) +
          ENNReal.ofReal ((θ - η) / b) := by rw [hcalc]

theorem uniformLocationLaw_event_le (θ η b : ℝ) (hb : 0 < b)
    {A : Set ℝ} (hA : MeasurableSet A) :
    uniformLocationLaw θ b A ≤ uniformLocationLaw η b A +
      ENNReal.ofReal (|θ - η| / b) := by
  rcases le_total θ η with hθ | hθ
  · simpa [abs_of_nonpos (sub_nonpos.mpr hθ)] using
      uniformLocationLaw_event_le_of_le θ η b hb hθ hA
  · simpa [abs_of_nonneg (sub_nonneg.mpr hθ)] using
      uniformLocationLaw_event_le_of_ge θ η b hb hθ hA

/-! ### Kernel and mechanism interfaces -/

/-- Kernel which adds centered uniform noise on `[-1/2,1/2]` after scaling by
`b`.  The privacy theorem below requires `b > 0`; the kernel itself is also
defined at `b = 0`, where it is a deterministic release. -/
def uniformKernel (b : ℝ) : Kernel ℝ ℝ :=
  (Kernel.id ×ₖ Kernel.const ℝ uniformHalfLaw).map
    (fun p : ℝ × ℝ => p.1 + b * p.2)

instance uniformKernel_isMarkov (b : ℝ) : IsMarkovKernel (uniformKernel b) := by
  unfold uniformKernel
  exact Kernel.IsMarkovKernel.map _ (by fun_prop)

@[simp] theorem uniformKernel_apply (b x : ℝ) :
    uniformKernel b x = uniformLocationLaw x b := by
  rw [uniformKernel, Kernel.map_apply _ (by fun_prop), Kernel.prod_apply]
  rw [Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  change uniformHalfLaw.map (fun z : ℝ => x + b * z) = _
  rw [uniformLocationLaw]

/-- The scalar query followed by centered uniform noise. -/
def uniformRelease {X : Type*} [MeasurableSpace X] {n : ℕ}
    (q : Dataset X n → ℝ) (hq : Measurable q) (b : ℝ) : Mechanism X ℝ n where
  kernel := (uniformKernel b).comap q hq
  markov := inferInstance

@[simp] theorem uniformRelease_apply {X : Type*} [MeasurableSpace X] {n : ℕ}
    (q : Dataset X n → ℝ) (hq : Measurable q) (b : ℝ) (S : Dataset X n) :
    (uniformRelease q hq b).kernel S = uniformLocationLaw (q S) b := by
  rw [uniformRelease, Kernel.comap_apply, uniformKernel_apply]

/-- A query with displacement at most `b δ` has an additive uniform-shift
privacy guarantee.  The theorem uses the exact event bound
`|q S - q T| / b`; the caller may choose any larger nonnegative defect. -/
theorem isApproxDP_uniformRelease_of_sensitivity
    {X : Type*} [MeasurableSpace X] {n : ℕ}
    (q : Dataset X n → ℝ) (hq : Measurable q) {b δ : ℝ}
    (hb : 0 < b) (_hδ : 0 ≤ δ)
    (hsens : ∀ S T : Dataset X n, Adjacent S T → |q S - q T| / b ≤ δ) :
    IsApproxDP (uniformRelease q hq b) 0 δ := by
  intro S T hST A hA
  rw [uniformRelease_apply q hq b S, uniformRelease_apply q hq b T]
  have hshift := uniformLocationLaw_event_le (q S) (q T) b hb hA
  have hdef : ENNReal.ofReal (|q S - q T| / b) ≤ approxDPDefect δ := by
    simpa only [approxDPDefect] using ENNReal.ofReal_le_ofReal (hsens S T hST)
  calc
    uniformLocationLaw (q S) b A ≤
        uniformLocationLaw (q T) b A + ENNReal.ofReal (|q S - q T| / b) := hshift
    _ ≤ uniformLocationLaw (q T) b A + approxDPDefect δ :=
      add_le_add_right hdef _
    _ = approxDPFactor 0 * uniformLocationLaw (q T) b A + approxDPDefect δ := by
      simp [approxDPFactor]

/- A convenient parameterization for a unit sensitivity query. -/
theorem isApproxDP_uniformRelease_unit
    {X : Type*} [MeasurableSpace X] {n : ℕ}
    (q : Dataset X n → ℝ) (hq : Measurable q) {δ : ℝ}
    (hδ : 0 ≤ δ) (hsens : ∀ S T : Dataset X n, Adjacent S T →
      |q S - q T| ≤ δ) :
    IsApproxDP (uniformRelease q hq 1) 0 δ := by
  apply isApproxDP_uniformRelease_of_sensitivity q hq one_pos hδ
  intro S T hST
  simpa using hsens S T hST

/-- A unit-sensitive query with uniform noise of scale `δ⁻¹` is
`(0, δ)`-private.  The positive-defect assumption is needed only to make the
noise scale strictly positive; the sensitivity condition itself is stated at
the natural unit scale. -/
theorem isApproxDP_uniformRelease_unitSensitivity_scaled
    {X : Type*} [MeasurableSpace X] {n : ℕ}
    (q : Dataset X n → ℝ) (hq : Measurable q) {δ : ℝ}
    (hδ : 0 < δ)
    (hsens : ∀ S T : Dataset X n, Adjacent S T →
      |q S - q T| ≤ 1) :
    IsApproxDP (uniformRelease q hq δ⁻¹) 0 δ := by
  apply isApproxDP_uniformRelease_of_sensitivity q hq (inv_pos.mpr hδ)
    hδ.le
  intro S T hST
  have hunit : |q S - q T| ≤ 1 := hsens S T hST
  calc
    |q S - q T| / δ⁻¹ = |q S - q T| * δ := by
      rw [div_inv_eq_mul]
    _ ≤ 1 * δ := by
      exact mul_le_mul_of_nonneg_right hunit hδ.le
    _ = δ := one_mul δ

/-! ### The zero-scale endpoint -/

@[simp] theorem uniformLocationLaw_zero (θ : ℝ) :
    uniformLocationLaw θ 0 = Measure.dirac θ := by
  rw [uniformLocationLaw]
  have he : (fun z : ℝ => θ + 0 * z) = (fun _ : ℝ => θ) := by
    funext z
    ring
  rw [he, Measure.map_const, measure_univ, one_smul]

@[simp] theorem uniformRelease_zero_apply
    {X : Type*} [MeasurableSpace X] {n : ℕ}
    (q : Dataset X n → ℝ) (hq : Measurable q) (S : Dataset X n) :
    (uniformRelease q hq 0).kernel S = Measure.dirac (q S) := by
  rw [uniformRelease_apply, uniformLocationLaw_zero]

/-- At zero scale the release is deterministic.  It is private under any
nonnegative budgets when the query is constant along adjacent datasets. -/
theorem isApproxDP_uniformRelease_zero_of_adjacent_eq
    {X : Type*} [MeasurableSpace X] {n : ℕ}
    (q : Dataset X n → ℝ) (hq : Measurable q) {ε δ : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hqeq : ∀ S T : Dataset X n, Adjacent S T → q S = q T) :
    IsApproxDP (uniformRelease q hq 0) ε δ := by
  apply isApproxDP_of_kernel_eq _ ε δ hε hδ
  intro S T hST
  rw [uniformRelease_zero_apply, uniformRelease_zero_apply, hqeq S T hST]

end FormalDP
