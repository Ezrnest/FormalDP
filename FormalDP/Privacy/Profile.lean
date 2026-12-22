import FormalDP.Privacy.ApproximateDPComposition
import FormalDP.Privacy.DPProfile
import FormalDP.Probability.Kernels

/-!
# Approximate-DP profile kernels

`ProfileKernel` is the abstract input-space object used by the DP limiting
problem.  Its domain is the complete profile space; a later risk functional
may restrict the inputs to the image of a score map.  The profile inequality
is event-wise, so the interface does not assume densities or absolute
continuity of the output laws.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP

variable {I X E Z W : Type*} [MeasurableSpace I] [MeasurableSpace X]
  [MeasurableSpace E] [MeasurableSpace Z]
  [MeasurableSpace W] [PseudoMetricSpace E]

/-- Multiplicative factor in the `κ`-profile inequality. -/
def profileFactor (κ d : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (κ * d))

/-- Additive defect in the `κ`-profile inequality. -/
def profileDefect (κ d : ℝ) : ℝ≥0∞ := ENNReal.ofReal (dpProfileDelta κ d)

/-! The factor and defect compose exactly along concatenated profile steps.
These identities keep the exponential bookkeeping in the privacy layer, so
kernel constructions need only supply the one-step event inequalities. -/

theorem profileFactor_mul_add (κ d e : ℝ) :
    profileFactor κ d * profileFactor κ e = profileFactor κ (d + e) := by
  unfold profileFactor
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  congr 1
  rw [← Real.exp_add]
  ring

theorem profileDefect_add
    {κ d e : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hd : 0 ≤ d) (he : 0 ≤ e) :
    profileDefect κ d + profileFactor κ d * profileDefect κ e =
      profileDefect κ (d + e) := by
  unfold profileDefect profileFactor
  have hδd : 0 ≤ dpProfileDelta κ d := dpProfileDelta_nonneg hκ hκ1 hd
  have hδe : 0 ≤ dpProfileDelta κ e := dpProfileDelta_nonneg hκ hκ1 he
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  rw [← ENNReal.ofReal_add hδd
    (mul_nonneg (Real.exp_nonneg _) hδe)]
  congr 1
  rw [dpProfileDelta, dpProfileDelta, dpProfileDelta, dpProfilePhi_add]
  ring

@[simp] theorem profileFactor_zero (d : ℝ) :
    profileFactor 0 d = 1 := by
  simp [profileFactor]

@[simp] theorem profileFactor_one (d : ℝ) :
    profileFactor 1 d = ENNReal.ofReal (Real.exp d) := by
  simp [profileFactor]

@[simp] theorem profileDefect_zero {d : ℝ} (hd : 0 ≤ d) :
    profileDefect 0 d = ENNReal.ofReal d := by
  simp [profileDefect, dpProfileDelta_zero hd]

@[simp] theorem profileDefect_one (d : ℝ) :
    profileDefect 1 d = 0 := by
  simp [profileDefect]

theorem profileFactor_mono_of_le {κ d e : ℝ} (hκ : 0 ≤ κ) (hde : d ≤ e) :
    profileFactor κ d ≤ profileFactor κ e := by
  unfold profileFactor
  apply ENNReal.ofReal_le_ofReal
  exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hde hκ))

theorem profileDefect_mono_of_le {κ d e : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hd : 0 ≤ d) (hde : d ≤ e) :
    profileDefect κ d ≤ profileDefect κ e := by
  unfold profileDefect
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_left
    (dpProfilePhi_mono hκ hd hde) (sub_nonneg.mpr hκ1)

/-- A Markov kernel obeying the profile inequality on every pair of inputs. -/
structure ProfileKernel (κ : ℝ) (E Z : Type*) [MeasurableSpace E]
    [MeasurableSpace Z] [PseudoMetricSpace E] where
  kernel : Kernel E Z
  markov : IsMarkovKernel kernel
  profile : ∀ x y : E, ∀ A : Set Z, MeasurableSet A →
    kernel x A ≤ profileFactor κ (dist x y) * kernel y A + profileDefect κ (dist x y)

namespace ProfileKernel

instance (K : ProfileKernel κ E Z) : IsMarkovKernel K.kernel := K.markov

theorem profile_event (K : ProfileKernel κ E Z) (x y : E)
    (A : Set Z) (hA : MeasurableSet A) :
    K.kernel x A ≤ profileFactor κ (dist x y) * K.kernel y A +
      profileDefect κ (dist x y) :=
  K.profile x y A hA

/-- Deterministic postprocessing retains the same profile. -/
def postprocess (K : ProfileKernel κ E Z) (f : Z → W) (hf : Measurable f) :
    ProfileKernel κ E W where
  kernel := K.kernel.map f
  markov := Kernel.IsMarkovKernel.map K.kernel hf
  profile := by
    intro x y A hA
    rw [Kernel.map_apply' K.kernel hf x hA, Kernel.map_apply' K.kernel hf y hA]
    exact K.profile x y (f ⁻¹' A) (hf hA)

@[simp] theorem postprocess_kernel (K : ProfileKernel κ E Z) (f : Z → W)
    (hf : Measurable f) (x : E) :
    (K.postprocess f hf).kernel x = (K.kernel x).map f :=
  Kernel.map_apply K.kernel hf x

/- Randomized postprocessing also preserves the profile.  The proof uses the
event/test equivalence, so it does not assume absolute continuity of the
profile output laws. -/
noncomputable def postprocessKernel (K : ProfileKernel κ E Z) (L : Kernel Z W)
    [IsMarkovKernel L] : ProfileKernel κ E W where
  kernel := L ∘ₖ K.kernel
  markov := inferInstance
  profile := by
    intro x y A hA
    let φ : RandomizedTest Z :=
      { toFun := fun z => L z A
        measurable := L.measurable_coe hA
        le_one := fun z => by
          calc
            L z A ≤ L z Set.univ := measure_mono (Set.subset_univ _)
            _ = 1 := measure_univ }
    have hφ := randomizedTest_rejection_le_of_event_le (K.kernel y) (K.kernel x)
      (profileFactor κ (dist x y)) (profileDefect κ (dist x y))
      (fun B hB => K.profile x y B hB) φ
    change (K.kernel x).bind L A ≤
      profileFactor κ (dist x y) * (K.kernel y).bind L A +
        profileDefect κ (dist x y)
    rw [Measure.bind_apply hA L.aemeasurable,
      Measure.bind_apply hA L.aemeasurable]
    exact hφ

@[simp] theorem postprocessKernel_kernel (K : ProfileKernel κ E Z)
    (L : Kernel Z W) [IsMarkovKernel L] (x : E) :
    (K.postprocessKernel L).kernel x = L ∘ₘ K.kernel x := rfl

/-- An input-independent probability mixture of a jointly measurable family
of profile kernels retains the same profile.  The explicit bounds on `κ`
record the manuscript's profile range; the integration argument itself only
uses the common componentwise inequality. -/
noncomputable def commonMixture (K : Kernel (I × E) Z) [IsMarkovKernel K]
    (π : Measure I) [IsProbabilityMeasure π]
    (_hκ : 0 ≤ κ) (_hκ1 : κ ≤ 1)
    (hprofile : ∀ i x y, ∀ A : Set Z, MeasurableSet A →
      K (i, x) A ≤ profileFactor κ (dist x y) * K (i, y) A +
        profileDefect κ (dist x y)) :
    ProfileKernel κ E Z where
  kernel := commonMixtureKernel π K
  markov := commonMixtureKernel_isMarkov π K
  profile := by
    intro x y A hA
    let u : I → ℝ≥0∞ := fun i => K (i, x) A
    let v : I → ℝ≥0∞ := fun i => K (i, y) A
    have hv : Measurable v := by
      exact (K.measurable_coe hA).comp (measurable_id.prodMk measurable_const)
    have huv : ∀ i, u i ≤ profileFactor κ (dist x y) * v i +
        profileDefect κ (dist x y) := by
      intro i
      exact hprofile i x y A hA
    rw [commonMixtureKernel_apply π K x hA, commonMixtureKernel_apply π K y hA]
    change (∫⁻ i, u i ∂π) ≤ profileFactor κ (dist x y) * (∫⁻ i, v i ∂π) +
      profileDefect κ (dist x y)
    calc
      (∫⁻ i, u i ∂π) ≤ ∫⁻ i, profileFactor κ (dist x y) * v i +
          profileDefect κ (dist x y) ∂π := lintegral_mono huv
      _ = profileFactor κ (dist x y) * (∫⁻ i, v i ∂π) +
          profileDefect κ (dist x y) := by
        rw [lintegral_add_left (hv.const_mul _), lintegral_const_mul _ hv,
          lintegral_const]
        simp [measure_univ]

@[simp] theorem commonMixture_apply (K : Kernel (I × E) Z) [IsMarkovKernel K]
    (π : Measure I) [IsProbabilityMeasure π]
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hprofile : ∀ i x y, ∀ A : Set Z, MeasurableSet A →
      K (i, x) A ≤ profileFactor κ (dist x y) * K (i, y) A +
        profileDefect κ (dist x y))
    (x : E) {A : Set Z} (hA : MeasurableSet A) :
    (commonMixture K π hκ hκ1 hprofile).kernel x A =
      ∫⁻ i, K (i, x) A ∂π :=
  commonMixtureKernel_apply π K x hA

theorem commonMixture_profile (K : Kernel (I × E) Z) [IsMarkovKernel K]
    (π : Measure I) [IsProbabilityMeasure π]
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hprofile : ∀ i x y, ∀ A : Set Z, MeasurableSet A →
      K (i, x) A ≤ profileFactor κ (dist x y) * K (i, y) A +
        profileDefect κ (dist x y))
    (x y : E) (A : Set Z) (hA : MeasurableSet A) :
    (commonMixture K π hκ hκ1 hprofile).kernel x A ≤
      profileFactor κ (dist x y) *
        (commonMixture K π hκ hκ1 hprofile).kernel y A +
      profileDefect κ (dist x y) :=
  (commonMixture K π hκ hκ1 hprofile).profile x y A hA

/-- A constant output law is a profile kernel whenever the profile budgets are
nonnegative on nonnegative distances. -/
def constant (κ : ℝ) (μ : Measure Z) [IsProbabilityMeasure μ]
    (hκ : 0 ≤ κ) : ProfileKernel κ E Z where
  kernel := Kernel.const E μ
  markov := inferInstance
  profile := by
    intro x y A hA
    have hd : 0 ≤ dist x y := dist_nonneg
    have hfactor : 1 ≤ profileFactor κ (dist x y) := by
      unfold profileFactor
      simpa only [ENNReal.ofReal_one] using
        (ENNReal.ofReal_le_ofReal (Real.one_le_exp (mul_nonneg hκ hd)))
    have hdefect : 0 ≤ profileDefect κ (dist x y) := by
      unfold profileDefect
      exact bot_le
    simp only [Kernel.const_apply]
    calc
      μ A = 1 * μ A := by rw [one_mul]
      _ ≤ profileFactor κ (dist x y) * μ A := mul_le_mul_left hfactor _
      _ ≤ profileFactor κ (dist x y) * μ A + profileDefect κ (dist x y) :=
        le_add_right le_rfl

/-- Pull a profile kernel back along a measurable query on datasets. -/
def mechanism (K : ProfileKernel κ E Z) (q : Dataset X n → E)
    (hq : Measurable q) : Mechanism X Z n where
  kernel := K.kernel.comap q hq
  markov := inferInstance

@[simp] theorem mechanism_apply (K : ProfileKernel κ E Z) (q : Dataset X n → E)
    (hq : Measurable q) (S : Dataset X n) :
    (K.mechanism q hq).kernel S = K.kernel (q S) := rfl

end ProfileKernel

variable {κ ε δ : ℝ} {n : ℕ}

/- A scalar query has a uniform bound on the metric displacement of adjacent
datasets.  Keeping the nonnegativity of the bound in the interface makes the
zero-sensitivity endpoint explicit and allows monotonicity of both profile
terms to be used without division by the displacement. -/
def ScalarSensitivity (q : Dataset X n → ℝ) (γ : ℝ) : Prop :=
  0 ≤ γ ∧ ∀ S T : Dataset X n, Adjacent S T → dist (q S) (q T) ≤ γ

omit [MeasurableSpace X] in
theorem scalarSensitivity_iff_abs_sub {q : Dataset X n → ℝ} {γ : ℝ} :
    ScalarSensitivity q γ ↔
      0 ≤ γ ∧ ∀ S T : Dataset X n, Adjacent S T → |q S - q T| ≤ γ := by
  simp only [ScalarSensitivity, Real.dist_eq]

/-- A profile kernel yields an event-wise DP mechanism whenever its two profile
terms are bounded on every ordered adjacent query pair.  The hypotheses are
pointwise on the actual query and therefore also cover zero-sensitivity and
degenerate profile limits without dividing by a distance. -/
theorem isApproxDP_of_profileKernel
    (K : ProfileKernel κ E Z) (q : Dataset X n → E) (hq : Measurable q)
    (hfactor : ∀ S T : Dataset X n, Adjacent S T →
      profileFactor κ (dist (q S) (q T)) ≤ approxDPFactor ε)
    (hdefect : ∀ S T : Dataset X n, Adjacent S T →
      profileDefect κ (dist (q S) (q T)) ≤ approxDPDefect δ) :
    IsApproxDP (K.mechanism q hq) ε δ := by
  intro S T hST A hA
  have hprofile := K.profile (q S) (q T) A hA
  rw [ProfileKernel.mechanism_apply, ProfileKernel.mechanism_apply]
  exact hprofile.trans <| add_le_add
    (mul_le_mul_of_nonneg_right (hfactor S T hST) (by exact bot_le))
    (hdefect S T hST)

theorem isApproxDP_of_scalarSensitivity
    (K : ProfileKernel κ ℝ Z) (q : Dataset X n → ℝ) (hq : Measurable q)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hsens : ScalarSensitivity q γ)
    (hfactor : profileFactor κ γ ≤ approxDPFactor ε)
    (hdefect : profileDefect κ γ ≤ approxDPDefect δ) :
    IsApproxDP (K.mechanism q hq) ε δ := by
  apply isApproxDP_of_profileKernel K q hq
  · intro S T hST
    exact (profileFactor_mono_of_le hκ (hsens.2 S T hST)).trans hfactor
  · intro S T hST
    exact (profileDefect_mono_of_le hκ hκ1 dist_nonneg (hsens.2 S T hST)).trans hdefect

theorem isApproxDP_of_scalarSensitivity_kappa_zero
    (K : ProfileKernel 0 ℝ Z) (q : Dataset X n → ℝ) (hq : Measurable q)
    {ε δ γ : ℝ} (hε : 0 ≤ ε) (hsens : ScalarSensitivity q γ)
    (hγδ : γ ≤ δ) :
    IsApproxDP (K.mechanism q hq) ε δ := by
  apply isApproxDP_of_scalarSensitivity K q hq (by norm_num) (by norm_num) hsens
  · rw [profileFactor_zero]
    exact approxDPFactor_ge_one hε
  · rw [profileDefect_zero hsens.1]
    exact ENNReal.ofReal_le_ofReal hγδ

theorem isApproxDP_of_scalarSensitivity_kappa_one
    (K : ProfileKernel 1 ℝ Z) (q : Dataset X n → ℝ) (hq : Measurable q)
    {ε γ : ℝ} (hsens : ScalarSensitivity q γ) (hγε : γ ≤ ε) :
    IsApproxDP (K.mechanism q hq) ε 0 := by
  apply isApproxDP_of_scalarSensitivity K q hq (by norm_num) (by norm_num) hsens
  · exact (profileFactor_mono_of_le (κ := (1 : ℝ)) (d := γ) (e := ε)
      (by norm_num) hγε).trans_eq (by simp [profileFactor, approxDPFactor])
  · simp

end FormalDP
end
