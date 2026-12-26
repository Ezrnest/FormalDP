import FormalDP.Probability.TotalVariation
import FormalDP.Probability.VectorLaplace
import FormalDP.Privacy.ProfileNoise
import FormalDP.Privacy.ApproximateDPLaplace
import FormalDP.Privacy.ApproximateDPFiniteProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Actual profile noise for finite-dimensional linear queries

The independent row-wise Laplace construction in
`lem:finite-dimensional-profile-noise`. At κ = 0 the same construction with
metric rate 2 uses both event and complement bounds to obtain the linear
TV bound. Zero rows are deterministic; dimension zero is included.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace FormalDP

private theorem exp_two_sub_one_le_mul_add (d : ℝ) (hd : 0 ≤ d) :
    Real.exp (2*d) - 1 ≤ d * (Real.exp (2*d) + 1) := by
  let F : ℝ → ℝ := fun x => x * Real.cosh x - Real.sinh x
  have hder (x : ℝ) : HasDerivAt F (x * Real.sinh x) x := by
    convert ((hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)).sub
      (Real.hasDerivAt_sinh x) using 1 <;> first | rfl | simp
  have hm : MonotoneOn F (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (by dsimp [F]; fun_prop)
      (fun x _ => (hder x).hasDerivWithinAt)
      (fun x hx => mul_nonneg (interior_subset hx) (Real.sinh_nonneg_iff.mpr (interior_subset hx)))
  have h := hm (by simp) hd hd
  dsimp [F] at h
  simp only [zero_mul, Real.sinh_zero, sub_self] at h
  have hs : Real.sinh d ≤ d * Real.cosh d := by linarith
  rw [Real.sinh_eq, Real.cosh_eq] at hs
  have hp : 0 ≤ 2 * Real.exp d := by positivity
  have hh := mul_le_mul_of_nonneg_right hs hp
  have he : Real.exp d * Real.exp (-d) = 1 := by rw [← Real.exp_add]; simp
  have he2 : Real.exp (2*d) = Real.exp d * Real.exp d := by rw [two_mul, Real.exp_add]
  rw [he2]
  nlinarith

/-- `lem:finite-dimensional-profile-noise` and the abstract-constant finiteness
paragraph: the sharp event-TV bound from two-sided pure privacy, including
the exact hyperbolic expression and its linear upper bound. -/
theorem probabilityTV_le_tanh_of_pure_two_distance {Z : Type*} [MeasurableSpace Z]
    (P Q : Measure Z) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {d : ℝ} (hd : 0 ≤ d)
    (hPQ : ∀ A : Set Z, MeasurableSet A →
      P A ≤ ENNReal.ofReal (Real.exp (2*d)) * Q A)
    (hQP : ∀ A : Set Z, MeasurableSet A →
      Q A ≤ ENNReal.ofReal (Real.exp (2*d)) * P A) :
    probabilityTV P Q ≤ ENNReal.ofReal (Real.tanh d) ∧ Real.tanh d ≤ d := by
  have ht : Real.tanh d = (Real.exp (2*d)-1)/(Real.exp (2*d)+1) := by
    rw [Real.tanh_eq]
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    have he : Real.exp d * Real.exp (-d) = 1 := by rw [← Real.exp_add]; simp
    have he2 : Real.exp (2*d) = Real.exp d * Real.exp d := by rw [two_mul, Real.exp_add]
    rw [he2]
    linear_combination -2 * Real.exp d * he
  have hdiff (μ ν : Measure Z) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      (hμν : ∀ A : Set Z, MeasurableSet A → μ A ≤ ENNReal.ofReal (Real.exp (2*d))*ν A)
      (hνμ : ∀ A : Set Z, MeasurableSet A → ν A ≤ ENNReal.ofReal (Real.exp (2*d))*μ A)
      (A : Set Z) (hA : MeasurableSet A) : μ.real A - ν.real A ≤ Real.tanh d := by
    have hr {μ ν : Measure Z} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
        (B : Set Z) (h : μ B ≤ ENNReal.ofReal (Real.exp (2*d))*ν B) :
        μ.real B ≤ Real.exp (2*d)*ν.real B := by
      have hreal := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) h
      simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
        Measure.real] using hreal
    have h1 := hr A (hμν A hA)
    have h2 := hr Aᶜ (hνμ Aᶜ hA.compl)
    simp only [measureReal_compl hA, probReal_univ] at h2
    rw [ht]
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith
  constructor
  · unfold probabilityTV
    refine iSup_le fun A => iSup_le fun hA => ENNReal.ofReal_le_ofReal ?_
    rw [abs_le]
    exact ⟨by linarith [hdiff Q P hQP hPQ A hA], hdiff P Q hPQ hQP A hA⟩
  · rw [ht]
    exact (div_le_iff₀ (by positivity)).mpr (exp_two_sub_one_le_mul_add d hd)

/-- A two-sided pure 2d likelihood bound implies the zero-profile event bound.
The proof uses the reverse inequality on the complement, retaining the sharp
factor needed at κ = 0. -/
theorem event_le_add_of_pure_two_distance {Z : Type*} [MeasurableSpace Z]
    (P Q : Measure Z) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {d : ℝ} (hd : 0 ≤ d)
    (hPQ : ∀ A : Set Z, MeasurableSet A →
      P A ≤ ENNReal.ofReal (Real.exp (2*d)) * Q A)
    (hQP : ∀ A : Set Z, MeasurableSet A →
      Q A ≤ ENNReal.ofReal (Real.exp (2*d)) * P A)
    (A : Set Z) (hA : MeasurableSet A) :
    P A ≤ Q A + ENNReal.ofReal d := by
  have hr {μ ν : Measure Z} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      (B : Set Z) (h : μ B ≤ ENNReal.ofReal (Real.exp (2*d)) * ν B) :
      μ.real B ≤ Real.exp (2*d) * ν.real B := by
    have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (measure_ne_top _ _)) h
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, Measure.real] using ht
  have h1 := hr A (hPQ A hA)
  have h2 := hr Aᶜ (hQP Aᶜ hA.compl)
  simp only [measureReal_compl hA, probReal_univ] at h2
  have hnum := exp_two_sub_one_le_mul_add d hd
  have hdiff : P.real A - Q.real A ≤ d := by
    have he : 0 < Real.exp (2*d) + 1 := by positivity
    apply (mul_le_mul_iff_of_pos_left he).mp
    nlinarith
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _)
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩)).mp
  rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hd]
  change P.real A ≤ Q.real A + d
  linarith

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [MeasurableSpace D] [BorelSpace D] {m : ℕ}

/-- Each target coordinate as an actual continuous linear functional. -/
def linearQueryRow (T : D →L[ℝ] E m) (i : Fin m) : D →L[ℝ] ℝ :=
  (PiLp.proj 2 (fun _ : Fin m => ℝ) i).comp T

omit [MeasurableSpace D] [BorelSpace D] in
@[simp] theorem linearQueryRow_apply (T : D →L[ℝ] E m) (i : Fin m) (x : D) :
    linearQueryRow T i x = T x i := rfl

/-- The manuscript's row scales m L_i / a, including deterministic zero rows. -/
def linearQueryLaplaceScales (T : D →L[ℝ] E m) (a : ℝ) : Fin m → ℝ :=
  fun i => m * ‖linearQueryRow T i‖ / a

/-- The same centered, square-integrable vector for every input. -/
def linearQueryLaplaceNoise (T : D →L[ℝ] E m) (a : ℝ) :
    FiniteDimensionalCenteredNoise m := vectorLaplaceNoise (linearQueryLaplaceScales T a)

/-- The actual linear-query release is the independent product of its scalar
Laplace releases. This identity also holds when rows or all dimensions vanish. -/
theorem linearQueryLaplaceNoise_kernel_eq_product (T : D →L[ℝ] E m) (a : ℝ) (x : D) :
    (linearQueryLaplaceNoise T a).noiseKernel (T x) =
      (Kernel.finiteProd m (fun i => (laplaceKernel (linearQueryLaplaceScales T a i)).comap
        (linearQueryRow T i) (linearQueryRow T i).measurable) x).map (WithLp.toLp 2) := by
  rw [FiniteDimensionalCenteredNoise.noiseKernel_apply,
    linearQueryLaplaceNoise, vectorLaplaceNoise_translatedLaw]
  rw [Kernel.finiteProd_apply_eq_pi m _ (fun _ => inferInstance)]
  refine congrArg (Measure.map (WithLp.toLp 2)) ?_
  refine congrArg Measure.pi ?_
  funext i
  rw [Kernel.comap_apply, laplaceKernel_apply, linearQueryRow_apply]

/-- Actual vector Laplace noise is pure metric-private at rate a. -/
theorem linearQueryLaplaceNoise_pure (T : D →L[ℝ] E m) {a : ℝ} (ha : 0 < a)
    (x y : D) (A : Set (E m)) (hA : MeasurableSet A) :
    (linearQueryLaplaceNoise T a).noiseKernel (T x) A ≤
      ENNReal.ofReal (Real.exp (a * dist x y)) *
        (linearQueryLaplaceNoise T a).noiseKernel (T y) A := by
  classical
  by_cases hm : m = 0
  · subst m
    have hTx : T x = T y := Subsingleton.elim _ _
    rw [hTx]
    have hc : 1 ≤ ENNReal.ofReal (Real.exp (a * dist x y)) :=
      ENNReal.one_le_ofReal.mpr (Real.one_le_exp (mul_nonneg ha.le dist_nonneg))
    exact le_mul_of_one_le_left' hc

  let K : Fin m → Kernel D ℝ := fun i =>
    (laplaceKernel (linearQueryLaplaceScales T a i)).comap
      (linearQueryRow T i) (linearQueryRow T i).measurable
  have hK (i : Fin m) : IsApproxDPKernel (K i)
      (fun u v => dist u v ≤ dist x y) (a / m * dist x y) 0 := by
    intro u v huv B hB
    simp only [K, Kernel.comap_apply, laplaceKernel_apply,
      approxDPDefect, ENNReal.ofReal_zero, add_zero]
    by_cases hi : linearQueryRow T i = 0
    · have he : linearQueryRow T i u = linearQueryRow T i v := by simp [hi]
      rw [he]
      have hb : 1 ≤ approxDPFactor (a / m * dist x y) := by
        simp only [approxDPFactor]
        exact ENNReal.one_le_ofReal.mpr (Real.one_le_exp (by positivity))
      exact le_mul_of_one_le_left' hb
    · have hL : 0 < ‖linearQueryRow T i‖ := norm_pos_iff.mpr hi
      have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr (Fin.pos i)
      have hb : 0 < linearQueryLaplaceScales T a i := by
        dsimp [linearQueryLaplaceScales]; positivity
      have hs : |linearQueryRow T i u - linearQueryRow T i v| ≤
          ‖linearQueryRow T i‖ * dist x y := by
        calc
          _ ≤ ‖linearQueryRow T i‖ * dist u v := by
            simpa only [map_sub, Real.norm_eq_abs, dist_eq_norm] using
              (linearQueryRow T i).le_opNorm (u - v)
          _ ≤ _ := mul_le_mul_of_nonneg_left huv hL.le
      have hdist : |linearQueryRow T i u - linearQueryRow T i v| /
          linearQueryLaplaceScales T a i ≤ a / m * dist x y := by
        apply (div_le_iff₀ hb).mpr
        calc
          _ ≤ ‖linearQueryRow T i‖ * dist x y := hs
          _ = _ := by dsimp [linearQueryLaplaceScales]; field_simp
      exact (laplaceLocationLaw_event_le _ _ _ hb hB).trans
        (mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hdist)) _)
  have hp := Kernel.isApproxDPKernel_finiteProd_pure m K
    (fun _ => a / m * dist x y) (fun _ => inferInstance) hK
  have he := hp x y le_rfl ((WithLp.toLp 2) ⁻¹' A) ((by fun_prop : Measurable
    (WithLp.toLp 2 : (Fin m → ℝ) → E m)) hA)
  simp only [approxDPDefect, ENNReal.ofReal_zero, add_zero] at he
  rw [linearQueryLaplaceNoise_kernel_eq_product, linearQueryLaplaceNoise_kernel_eq_product,
    Measure.map_apply (by fun_prop) hA, Measure.map_apply (by fun_prop) hA]
  have hsum : (∑ _ : Fin m, a / m * dist x y) = a * dist x y := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hmreal : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    field_simp
  simpa only [hsum, approxDPFactor] using he

/-- Positive shares use their pure metric rate; the zero share uses rate 2. -/
def linearProfileNoiseRate (κ : ℝ) : ℝ := if κ = 0 then 2 else κ

theorem linearProfileNoiseRate_pos {κ : ℝ} (hκ : 0 ≤ κ) :
    0 < linearProfileNoiseRate κ := by
  unfold linearProfileNoiseRate
  split_ifs with h
  · norm_num
  · exact lt_of_le_of_ne hκ (Ne.symm h)

/-- The explicit row-wise Laplace vector in the finite-dimensional noise lemma. -/
def linearProfileNoise (T : D →L[ℝ] E m) (κ : ℝ) :
    FiniteDimensionalCenteredNoise m :=
  linearQueryLaplaceNoise T (linearProfileNoiseRate κ)

/-- The same actual additive noise satisfies the full profile, including κ = 0. -/
theorem linearProfileNoise_event (T : D →L[ℝ] E m) {κ : ℝ} (hκ : 0 ≤ κ)
    (x y : D) (A : Set (E m)) (hA : MeasurableSet A) :
    (linearProfileNoise T κ).noiseKernel (T x) A ≤
      profileFactor κ (dist x y) * (linearProfileNoise T κ).noiseKernel (T y) A +
        profileDefect κ (dist x y) := by
  by_cases hk : κ = 0
  · subst κ
    simp only [linearProfileNoise, linearProfileNoiseRate, ↓reduceIte,
      profileFactor_zero, one_mul, profileDefect_zero dist_nonneg]
    apply event_le_add_of_pure_two_distance _ _ dist_nonneg
    · intro B hB
      exact linearQueryLaplaceNoise_pure T (by norm_num : (0 : ℝ) < 2) x y B hB
    · intro B hB
      simpa only [dist_comm] using
        linearQueryLaplaceNoise_pure T (by norm_num : (0 : ℝ) < 2) y x B hB
    · exact hA
  · have hpos : 0 < κ := lt_of_le_of_ne hκ (Ne.symm hk)
    have hp := linearQueryLaplaceNoise_pure T hpos x y A hA
    simp only [linearProfileNoise, linearProfileNoiseRate, ite_eq_right hk, profileFactor]
    exact hp.trans (le_add_right le_rfl)

/-- The measurable Markov profile channel x ↦ Law(Tx + ζ), with actual noise
centering and finite second moment stored by `linearProfileNoise`. -/
def linearProfileKernel (T : D →L[ℝ] E m) (κ : ℝ) (hκ : 0 ≤ κ) :
    ProfileKernel κ D (E m) where
  kernel := (linearProfileNoise T κ).noiseKernel.comap T T.measurable
  markov := inferInstance
  profile := by
    intro x y A hA
    simpa only [Kernel.comap_apply] using linearProfileNoise_event T hκ x y A hA

@[simp] theorem linearProfileKernel_apply (T : D →L[ℝ] E m) (κ : ℝ) (hκ : 0 ≤ κ) (x : D) :
    (linearProfileKernel T κ hκ).kernel x = (linearProfileNoise T κ).translatedLaw (T x) := by
  rw [linearProfileKernel, Kernel.comap_apply, FiniteDimensionalCenteredNoise.noiseKernel_apply]

/-- `lem:finite-dimensional-profile-noise`: a single actual centered L² noise
vector realizes a profile channel for every continuous linear target map.
No injectivity or nonzero-row hypothesis is imposed. -/
theorem exists_linear_profile_noise (T : D →L[ℝ] E m) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ (N : FiniteDimensionalCenteredNoise m) (K : ProfileKernel κ D (E m)),
      ∀ x : D, K.kernel x = N.law.map (fun z => T x + z) := by
  refine ⟨linearProfileNoise T κ, linearProfileKernel T κ hκ, ?_⟩
  intro x
  exact linearProfileKernel_apply T κ hκ x

/-- On finite-dimensional input spaces, every linear map supplies its own
continuity proof. This is the manuscript's finite count-space statement. -/
theorem exists_linear_profile_noise_of_finiteDimensional [FiniteDimensional ℝ D]
    (T : D →ₗ[ℝ] E m) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ (N : FiniteDimensionalCenteredNoise m) (K : ProfileKernel κ D (E m)),
      ∀ x : D, K.kernel x = N.law.map (fun z => T x + z) :=
  exists_linear_profile_noise (LinearMap.toContinuousLinearMap T) hκ

/-- Calibration of the profile acts on the same actual additive release. -/
theorem linearProfileKernel_mechanism_eq_noise {X : Type*} [MeasurableSpace X] {n : ℕ}
    (T : D →L[ℝ] E m) (κ : ℝ) (hκ : 0 ≤ κ)
    (q : Dataset X n → D) (hq : Measurable q) :
    (linearProfileKernel T κ hκ).mechanism q hq =
      (linearProfileNoise T κ).mechanism (fun S => T (q S)) (T.measurable.comp hq) := by
  rfl

/-- No profile certificate is supplied here: the row-wise Laplace construction
provides it. Only the chosen query's finite-budget calibration remains. -/
theorem linearProfileNoise_mechanism_isApproxDP {X : Type*} [MeasurableSpace X] {n : ℕ}
    (T : D →L[ℝ] E m) {κ ε δ : ℝ} (hκ : 0 ≤ κ)
    (q : Dataset X n → D) (hq : Measurable q)
    (hfactor : ∀ S R : Dataset X n, Adjacent S R →
      profileFactor κ (dist (q S) (q R)) ≤ approxDPFactor ε)
    (hdefect : ∀ S R : Dataset X n, Adjacent S R →
      profileDefect κ (dist (q S) (q R)) ≤ approxDPDefect δ) :
    IsApproxDP ((linearProfileNoise T κ).mechanism
      (fun S => T (q S)) (T.measurable.comp hq)) ε δ := by
  rw [← linearProfileKernel_mechanism_eq_noise T κ hκ q hq]
  exact isApproxDP_of_profileKernel (linearProfileKernel T κ hκ) q hq hfactor hdefect

/-- The row scales vary continuously with the linear query, even where a
row vanishes. The profile share is fixed across the parameter family. -/
theorem linearQueryLaplaceScales_continuous {S : Type*} [TopologicalSpace S]
    (T : S → D →L[ℝ] E m) (hT : Continuous T) (a : ℝ) :
    Continuous (fun t => linearQueryLaplaceScales (T t) a) := by
  apply continuous_pi
  intro i
  have hr : Continuous (fun t => linearQueryRow (T t) i) :=
    hT.const_clm_comp (PiLp.proj 2 (fun _ : Fin m => ℝ) i)
  exact (continuous_const.mul hr.norm).div_const a

/-- Exact energy of the actual row-wise profile noise. Zero rows and dimension
zero contribute zero, and κ=0 uses its positive rate 2. -/
theorem linearProfileNoise_secondMoment (T : D →L[ℝ] E m) (κ : ℝ) :
    (linearProfileNoise T κ).secondMoment =
      ∑ i : Fin m, 2 * (linearQueryLaplaceScales T (linearProfileNoiseRate κ) i) ^ 2 :=
  vectorLaplaceNoise_secondMoment _

theorem linearProfileNoise_secondMoment_continuous {S : Type*} [TopologicalSpace S]
    (T : S → D →L[ℝ] E m) (hT : Continuous T) (κ : ℝ) :
    Continuous (fun t => (linearProfileNoise (T t) κ).secondMoment) := by
  simp_rw [linearProfileNoise_secondMoment]
  apply continuous_finsetSum
  intro i _
  exact continuous_const.mul
    (((continuous_apply i).comp (linearQueryLaplaceScales_continuous T hT _)).pow 2)

/-- One finite constant bounds the actual weighted noise energies throughout
a compact family of linear readouts. No noise-moment certificate is supplied. -/
theorem linearProfileNoise_weightedSecondMoment_bounded_on_compact
    {S : Type*} [TopologicalSpace S] (T : S → D →L[ℝ] E m) (hT : Continuous T)
    (K : Set S) (hK : IsCompact K) (κ : ℝ) (W : E m →L[ℝ] E m) :
    ∃ C ≥ 0, ∀ t ∈ K, (linearProfileNoise (T t) κ).weightedSecondMoment W ≤ C := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (linearProfileNoise_secondMoment_continuous T hT κ).continuousOn
  refine ⟨‖W‖ * max B 0, by positivity, ?_⟩
  intro t ht
  apply ((linearProfileNoise (T t) κ).weightedSecondMoment_le_opNorm W).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hi : |(linearProfileNoise (T t) κ).secondMoment| ≤ B := by
    simpa only [Real.norm_eq_abs] using hB t ht
  exact (le_abs_self _).trans (hi.trans (le_max_left _ _))

section Family
variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
  [SecondCountableTopology S] [SecondCountableTopology D]

/-- A jointly measurable family of the actual linear profile channels.
The same explicit Laplace construction is used when the readout is selected
by a private pilot, including at zero rows and both profile endpoints. -/
def linearProfileFamilyKernel (T : S → D →L[ℝ] E m) (hT : Continuous T) (κ : ℝ) :
    Kernel (S × D) (E m) :=
  vectorLaplaceLocationKernel (fun tx : S × D => T tx.1 tx.2)
    (fun tx : S × D => linearQueryLaplaceScales (T tx.1) (linearProfileNoiseRate κ))
    (((hT.comp continuous_fst).clm_apply continuous_snd).measurable)
    (((linearQueryLaplaceScales_continuous T hT _).comp continuous_fst).measurable)

instance linearProfileFamilyKernel_isMarkov
    (T : S → D →L[ℝ] E m) (hT : Continuous T) (κ : ℝ) :
    IsMarkovKernel (linearProfileFamilyKernel T hT κ) := by
  unfold linearProfileFamilyKernel
  infer_instance

@[simp] theorem linearProfileFamilyKernel_apply
    (T : S → D →L[ℝ] E m) (hT : Continuous T) (κ : ℝ) (t : S) (x : D) :
    linearProfileFamilyKernel T hT κ (t, x) =
      (linearProfileNoise (T t) κ).translatedLaw (T t x) := by
  exact vectorLaplaceLocationKernel_apply _ _ _ _ _

/-- Conditional privacy belongs to the same jointly measurable kernel that
will be composed with the pilot; it is not a separate pointwise choice. -/
theorem linearProfileFamilyKernel_event
    (T : S → D →L[ℝ] E m) (hT : Continuous T) {κ : ℝ} (hκ : 0 ≤ κ)
    (t : S) (x y : D) (A : Set (E m)) (hA : MeasurableSet A) :
    linearProfileFamilyKernel T hT κ (t, x) A ≤
      profileFactor κ (dist x y) * linearProfileFamilyKernel T hT κ (t, y) A +
        profileDefect κ (dist x y) := by
  simpa only [linearProfileFamilyKernel_apply,
    FiniteDimensionalCenteredNoise.noiseKernel_apply] using
    linearProfileNoise_event (T t) hκ x y A hA

end Family

section MeasurableFamily
variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [MeasurableSpace D] [BorelSpace D] [FiniteDimensional ℝ D] {m : ℕ}
  {S : Type*} [MeasurableSpace S]

/-- The actual linear profile channel for a merely measurable readout family.
This permits a pilot to choose locally defined readouts at chart boundaries. -/
def linearProfileMeasurableFamilyKernel
    (T : S → D →L[ℝ] E m) (hT : Measurable T) (κ : ℝ) : Kernel (S × D) (E m) :=
  (linearProfileFamilyKernel (fun L : D →L[ℝ] E m => L) continuous_id κ).comap
    (fun tx => (T tx.1, tx.2)) ((hT.comp measurable_fst).prodMk measurable_snd)

instance linearProfileMeasurableFamilyKernel_isMarkov
    (T : S → D →L[ℝ] E m) (hT : Measurable T) (κ : ℝ) :
    IsMarkovKernel (linearProfileMeasurableFamilyKernel T hT κ) := by
  unfold linearProfileMeasurableFamilyKernel
  infer_instance

@[simp] theorem linearProfileMeasurableFamilyKernel_apply
    (T : S → D →L[ℝ] E m) (hT : Measurable T) (κ : ℝ) (t : S) (x : D) :
    linearProfileMeasurableFamilyKernel T hT κ (t, x) =
      (linearProfileNoise (T t) κ).translatedLaw (T t x) := by
  simp [linearProfileMeasurableFamilyKernel]
end MeasurableFamily

end FormalDP
