import FormalDP.PrivateStatistics.Risk.ScalarProfileFolner
import FormalDP.PrivateStatistics.Risk.ScalarProfileSymmetrization
import FormalDP.PrivateStatistics.Risk.ScalarProfileFiniteAverage
import FormalDP.PrivateStatistics.Risk.ScalarProfileSymmetricLowerBound
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace FormalDP

/-- A scalar profile kernel together with an explicit symmetric atomless
additive noise representation.  The restriction is part of the type: the
minimax theorem below does not quantify over arbitrary non-additive kernels. -/
structure ScalarSymmetricAtomlessAdditiveProfile (κ : ℝ) where
  kernel : ProfileKernel κ ℝ ℝ
  noise : Measure ℝ
  probability : IsProbabilityMeasure noise
  additive : ∀ x : ℝ, kernel.kernel x = noise.map (fun z : ℝ => x + z)
  symmetric : ∀ A : Set ℝ, MeasurableSet A →
    noise A = noise ((fun z : ℝ => -z) ⁻¹' A)
  atomless : noise ({0} : Set ℝ) = 0

namespace ScalarSymmetricAtomlessAdditiveProfile

instance (A : ScalarSymmetricAtomlessAdditiveProfile κ) :
    IsProbabilityMeasure A.noise := A.probability

/-- The extended squared moment of the represented additive noise. -/
def noiseSecondMoment
    (A : ScalarSymmetricAtomlessAdditiveProfile κ) : ℝ≥0∞ :=
  ∫⁻ z : ℝ, ENNReal.ofReal (z ^ 2) ∂A.noise

/-- Finite extended second moment gives actual scalar L² integrability. -/
theorem noise_memLp_two (A : ScalarSymmetricAtomlessAdditiveProfile κ)
    (hfinite : A.noiseSecondMoment ≠ ∞) : MemLp (fun z : ℝ => z) 2 A.noise := by
  apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
  exact (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
    (Filter.Eventually.of_forall (fun z : ℝ => sq_nonneg z))).mp hfinite

/-- Reflection symmetry centers the actual integral. -/
theorem noise_centered (A : ScalarSymmetricAtomlessAdditiveProfile κ) :
    (∫ z : ℝ, z ∂A.noise) = 0 := by
  have hm : A.noise.map (fun z : ℝ => -z) = A.noise := by
    ext B hB
    rw [Measure.map_apply (by fun_prop) hB]
    exact (A.symmetric B hB).symm
  have hi := integral_map (μ := A.noise) (φ := fun z : ℝ => -z) (f := fun z : ℝ => z)
    (by fun_prop) (by fun_prop)
  rw [hm] at hi
  change (∫ z : ℝ, z ∂A.noise) = ∫ z : ℝ, -z ∂A.noise at hi
  rw [integral_neg] at hi
  linarith

/-- The line-profile objective, written as the worst centred risk over all
inputs. -/
def worstSecondMoment
    (A : ScalarSymmetricAtomlessAdditiveProfile κ) : ℝ≥0∞ :=
  ⨆ x : ℝ, ProfileKernel.scalarCenteredSecondMoment A.kernel x

theorem centeredSecondMoment_eq_noise
    (A : ScalarSymmetricAtomlessAdditiveProfile κ) (x : ℝ) :
    ProfileKernel.scalarCenteredSecondMoment A.kernel x = A.noiseSecondMoment := by
  unfold ProfileKernel.scalarCenteredSecondMoment noiseSecondMoment
  rw [A.additive x]
  rw [MeasureTheory.lintegral_map (by fun_prop) (by fun_prop)]
  apply MeasureTheory.lintegral_congr
  intro z
  congr 1
  ring

theorem worstSecondMoment_eq_noise
    (A : ScalarSymmetricAtomlessAdditiveProfile κ) :
    A.worstSecondMoment = A.noiseSecondMoment := by
  unfold worstSecondMoment
  rw [show (⨆ x : ℝ, ProfileKernel.scalarCenteredSecondMoment A.kernel x) =
      ⨆ _ : ℝ, A.noiseSecondMoment by
    apply iSup_congr
    intro x
    exact A.centeredSecondMoment_eq_noise x]
  exact iSup_const

/- Simultaneous translation is invisible for an additive profile: translating
   the input and translating the output back leaves the same noise law.  This
   is the exact closure fact used when finite translation averages are applied
   to a member of the additive competition class. -/
theorem translated_kernel_eq
    (A : ScalarSymmetricAtomlessAdditiveProfile κ) (a x : ℝ) :
    (A.kernel.translated a).kernel x = A.kernel.kernel x := by
  rw [ProfileKernel.translated_kernel_apply, A.additive (x + a)]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  calc
    Measure.map ((fun z : ℝ => z - a) ∘ (fun z : ℝ => x + a + z)) A.noise =
        A.noise.map (fun z : ℝ => x + z) := by
      congr 1
      funext z
      dsimp
      ring
    _ = A.kernel.kernel x := (A.additive x).symm

/- Consequently every finite simultaneous-translation average of an additive
   member is pointwise the same kernel.  This is a finite-stage closure
   statement; it does not assume or construct a Følner limit. -/
theorem finiteTranslationAverage_kernel_eq
    (A : ScalarSymmetricAtomlessAdditiveProfile κ)
    {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (x : ℝ) :
    (ProfileKernel.finiteTranslationAverage A.kernel a hn hκ hκ1).kernel x =
      A.kernel.kernel x := by
  apply Measure.ext
  intro S hS
  rw [ProfileKernel.finiteTranslationAverage_kernel_apply
    A.kernel a hn hκ hκ1 x S hS]
  have hEq : ∀ i : Fin n,
      (A.kernel.translated (a i)).kernel x S = A.kernel.kernel x S := by
    intro i
    rw [A.translated_kernel_eq (a i) x]
  simp_rw [hEq]
  rw [lintegral_const, measure_univ]
  simp

/- The preceding identity packages as a closure operation on the restricted
   competition class itself. -/
noncomputable def finiteTranslationAverageProfile
    (A : ScalarSymmetricAtomlessAdditiveProfile κ)
    {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    ScalarSymmetricAtomlessAdditiveProfile κ :=
  { kernel := ProfileKernel.finiteTranslationAverage A.kernel a hn hκ hκ1
    noise := A.noise
    probability := A.probability
    additive := by
      intro x
      rw [finiteTranslationAverage_kernel_eq A hn a hκ hκ1 x]
      exact A.additive x
    symmetric := A.symmetric
    atomless := A.atomless }

theorem finiteTranslationAverage_worstSecondMoment_eq
    (A : ScalarSymmetricAtomlessAdditiveProfile κ)
    {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    (⨆ x : ℝ, ProfileKernel.scalarCenteredSecondMoment
      (ProfileKernel.finiteTranslationAverage A.kernel a hn hκ hκ1) x) =
      A.worstSecondMoment := by
  unfold worstSecondMoment
  apply iSup_congr
  intro x
  unfold ProfileKernel.scalarCenteredSecondMoment
  rw [A.finiteTranslationAverage_kernel_eq hn a hκ hκ1 x]

end ScalarSymmetricAtomlessAdditiveProfile

/-- The scalar minimax value over the explicitly represented symmetric
atomless additive class. -/
def scalarSymmetricAtomlessAdditiveMinimaxMoment (κ : ℝ) : ℝ≥0∞ :=
  ⨅ A : ScalarSymmetricAtomlessAdditiveProfile κ, A.worstSecondMoment

private theorem measure_event_eq_neg_preimage
    {μ : Measure ℝ} [μ.IsNegInvariant] (A : Set ℝ)
    (hA : MeasurableSet A) :
    μ A = μ ((fun z : ℝ => -z) ⁻¹' A) := by
  calc
    μ A = (Measure.map (fun z : ℝ => -z) μ) A := by
      rw [Measure.map_neg_eq_self]
    _ = μ ((fun z : ℝ => -z) ⁻¹' A) := Measure.map_apply (by fun_prop) hA

private lemma withDensity_ofReal_isNegInvariant {f : ℝ → ℝ}
    (hf : Measurable f) (heven : ∀ x : ℝ, f (-x) = f x) :
    Measure.IsNegInvariant
      (volume.withDensity (fun x => ENNReal.ofReal (f x))) := by
  let μ : Measure ℝ := volume.withDensity (fun x => ENNReal.ofReal (f x))
  have hneg : Measurable (fun x : ℝ => -x) := by fun_prop
  have hvol : Measure.map (fun x : ℝ => -x) (volume : Measure ℝ) = volume := by
    exact Measure.map_neg_eq_self (volume : Measure ℝ)
  have hf' : Measurable (fun x : ℝ => ENNReal.ofReal (f x)) := hf.ennreal_ofReal
  have hfneg : ∀ x : ℝ, ENNReal.ofReal (f (-x)) = ENNReal.ofReal (f x) := by
    intro x
    rw [heven]
  refine ⟨?_⟩
  apply Measure.ext
  intro A hA
  rw [Measure.neg, Measure.map_apply hneg hA]
  rw [withDensity_apply _ (hA.preimage hneg), withDensity_apply _ hA]
  have hc := setLIntegral_map (μ := (volume : Measure ℝ)) (s := A)
    hA hf' hneg
  rw [hvol] at hc
  calc
    (∫⁻ (a : ℝ) in (fun x => -x) ⁻¹' A,
        ENNReal.ofReal (f a) ∂volume) =
        ∫⁻ (a : ℝ) in (fun x => -x) ⁻¹' A,
          ENNReal.ofReal (f (-a)) ∂volume := by
      apply setLIntegral_congr_fun
      · exact MeasurableSet.preimage hA hneg
      · intro x hx
        exact (hfneg x).symm
    _ = ∫⁻ (a : ℝ) in A, ENNReal.ofReal (f a) ∂volume := hc.symm

private lemma standardLaplaceLaw_isNegInvariant :
    Measure.IsNegInvariant standardLaplaceLaw := by
  exact withDensity_ofReal_isNegInvariant
    (by
      apply Continuous.measurable
      unfold standardLaplacePDF
      fun_prop) (fun x => by simp [standardLaplacePDF, abs_neg])

private lemma uniformHalfLaw_isNegInvariant :
    Measure.IsNegInvariant uniformHalfLaw := by
  let s : Set ℝ := Set.Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ)
  have hs : (fun x : ℝ => -x) ⁻¹' s = s := by
    ext x
    constructor <;> intro hx
    · constructor <;> linarith [hx.1, hx.2]
    · constructor <;> linarith [hx.1, hx.2]
  have hvol : Measure.map (fun x : ℝ => -x) (volume : Measure ℝ) = volume := by
    exact Measure.map_neg_eq_self (volume : Measure ℝ)
  refine ⟨?_⟩
  change Measure.map (fun x : ℝ => -x) (volume.restrict s) = volume.restrict s
  calc
    Measure.map (fun x : ℝ => -x) (volume.restrict s) =
        Measure.map (fun x : ℝ => -x) (volume.restrict ((fun x : ℝ => -x) ⁻¹' s)) := by
      rw [hs]
    _ = (Measure.map (fun x : ℝ => -x) volume).restrict s :=
      (measurableEmbedding_neg.restrict_map volume s).symm
    _ = volume.restrict s := by rw [hvol]

private lemma truncatedLaplaceLaw_isNegInvariant {κ L : ℝ} :
    Measure.IsNegInvariant (truncatedLaplaceLaw κ L) := by
  exact withDensity_ofReal_isNegInvariant
    (truncatedLaplacePDF_measurable κ L)
    (fun x => truncatedLaplacePDF_neg κ L x)

private lemma uniformHalfLaw_zero_atom : uniformHalfLaw ({0} : Set ℝ) = 0 := by
  rw [uniformHalfLaw]
  exact measure_singleton 0

private lemma standardLaplaceLaw_zero_atom : standardLaplaceLaw ({0} : Set ℝ) = 0 := by
  rw [standardLaplaceLaw]
  exact measure_singleton 0

private lemma truncatedLaplaceLaw_zero_atom {κ L : ℝ} :
    truncatedLaplaceLaw κ L ({0} : Set ℝ) = 0 := by
  rw [truncatedLaplaceLaw]
  exact measure_singleton 0

private def uniformCandidate : ScalarSymmetricAtomlessAdditiveProfile 0 :=
  { kernel := uniformZeroProfileKernel
    noise := uniformHalfLaw
    probability := uniformHalfLaw_probability
    additive := by
      intro x
      rw [uniformZeroProfileKernel_apply]
      simp [uniformLocationLaw]
    symmetric := by
      letI : Measure.IsNegInvariant uniformHalfLaw := uniformHalfLaw_isNegInvariant
      intro A hA
      exact measure_event_eq_neg_preimage A hA
    atomless := uniformHalfLaw_zero_atom }

private def laplaceCandidate : ScalarSymmetricAtomlessAdditiveProfile 1 :=
  { kernel := laplaceOneProfileKernel
    noise := standardLaplaceLaw
    probability := standardLaplaceLaw_probability
    additive := by
      intro x
      rw [laplaceOneProfileKernel_apply]
      simp [laplaceLocationLaw]
    symmetric := by
      letI : Measure.IsNegInvariant standardLaplaceLaw := standardLaplaceLaw_isNegInvariant
      intro A hA
      exact measure_event_eq_neg_preimage A hA
    atomless := standardLaplaceLaw_zero_atom }

private def truncatedCandidate {κ : ℝ} (hκ : 0 < κ) (hκlt : κ < 1) :
    ScalarSymmetricAtomlessAdditiveProfile κ := by
  let L : ℝ := scalarProfileInteriorThreshold κ / κ
  have hL : 0 < L := by
    dsimp [L]
    exact div_pos (scalarProfileInteriorThreshold_pos hκ hκlt) hκ
  let K := truncatedLaplaceProfileKernel_of_interior_radius hκ hκlt
  refine
    { kernel := K
      noise := truncatedLaplaceLaw κ L
      probability := truncatedLaplaceLaw_isProbability κ L hκ hL
      additive := ?_
      symmetric := ?_
      atomless := truncatedLaplaceLaw_zero_atom }
  · intro x
    change truncatedLaplaceKernel κ L x = _
    exact truncatedLaplaceKernel_apply κ L x hκ hL
  · letI : Measure.IsNegInvariant (truncatedLaplaceLaw κ L) :=
      truncatedLaplaceLaw_isNegInvariant
    intro A hA
    exact measure_event_eq_neg_preimage A hA

private theorem candidate_moment_eq (A : ScalarSymmetricAtomlessAdditiveProfile κ)
    {v : ℝ} (hv : (∫ z : ℝ, z ^ 2 ∂A.noise) = v)
    (hint : Integrable (fun z : ℝ => z ^ 2) A.noise) :
    A.worstSecondMoment = ENNReal.ofReal v := by
  rw [A.worstSecondMoment_eq_noise]
  unfold ScalarSymmetricAtomlessAdditiveProfile.noiseSecondMoment
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall (fun z : ℝ => sq_nonneg z))]
  exact congrArg ENNReal.ofReal hv

private theorem uniformCandidate_moment :
    uniformCandidate.worstSecondMoment = ENNReal.ofReal (scalarProfileMoment 0) := by
  have h := candidate_moment_eq uniformCandidate
    (v := scalarProfileMoment 0)
    (by simpa [uniformCandidate] using uniformHalfLaw_integral_sq)
    uniformHalfLaw_integrable_sq
  simpa [scalarProfileMoment] using h

private theorem laplaceCandidate_moment :
    laplaceCandidate.worstSecondMoment = ENNReal.ofReal (scalarProfileMoment 1) := by
  have h := candidate_moment_eq laplaceCandidate
    (v := scalarProfileMoment 1)
    (by simpa [laplaceCandidate] using standardLaplaceLaw_integral_sq)
    standardLaplaceLaw_integrable_sq
  simpa [scalarProfileMoment] using h

private theorem truncatedCandidate_moment {κ : ℝ}
    (hκ : 0 < κ) (hκlt : κ < 1) :
    (truncatedCandidate hκ hκlt).worstSecondMoment =
      ENNReal.ofReal (scalarProfileMoment κ) := by
  let L : ℝ := scalarProfileInteriorThreshold κ / κ
  have hL : 0 < L := by
    dsimp [L]
    exact div_pos (scalarProfileInteriorThreshold_pos hκ hκlt) hκ
  have h := candidate_moment_eq (truncatedCandidate hκ hκlt)
    (v := scalarProfileMoment κ)
    (by simpa [truncatedCandidate, L] using
      ((scalarProfileMoment_eq_truncatedLaplaceLaw_integral_sq hκ hκlt).symm))
    (by simpa [truncatedCandidate, L] using
      (truncatedLaplaceLaw_integrable_sq κ L hκ hL))
  exact h

/-- The explicit optimal scalar noise in the original profile units. -/
def scalarProfileOptimalLaw (κ : ℝ) : Measure ℝ :=
  if κ = 0 then uniformHalfLaw
  else if κ = 1 then standardLaplaceLaw
  else truncatedLaplaceLaw κ (scalarProfileInteriorThreshold κ / κ)

/-- The canonical attaining profile has this explicit law, including both endpoints. -/
theorem exists_scalarProfileMoment_attaining_additive_eq_optimalLaw
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    ∃ A : ScalarSymmetricAtomlessAdditiveProfile κ,
      A.noise = scalarProfileOptimalLaw κ ∧
      A.noiseSecondMoment = ENNReal.ofReal (scalarProfileMoment κ) := by
  suffices ∃ A : ScalarSymmetricAtomlessAdditiveProfile κ,
      A.noise = scalarProfileOptimalLaw κ ∧
      A.worstSecondMoment = ENNReal.ofReal (scalarProfileMoment κ) by
    obtain ⟨A, he, hA⟩ := this
    exact ⟨A, he, A.worstSecondMoment_eq_noise.symm.trans hA⟩
  by_cases h0 : κ = 0
  · subst κ
    exact ⟨uniformCandidate, by simp [uniformCandidate, scalarProfileOptimalLaw],
      uniformCandidate_moment⟩
  by_cases h1 : κ = 1
  · subst κ
    exact ⟨laplaceCandidate, by simp [laplaceCandidate, scalarProfileOptimalLaw],
      laplaceCandidate_moment⟩
  have hp : 0 < κ := lt_of_le_of_ne hκ (Ne.symm h0)
  have hl : κ < 1 := lt_of_le_of_ne hκ1 h1
  exact ⟨truncatedCandidate hp hl, by simp [truncatedCandidate, scalarProfileOptimalLaw, h0, h1],
    truncatedCandidate_moment hp hl⟩

/-- The canonical noise gives an additive attaining profile, including both endpoints. -/
theorem exists_scalarProfileMoment_attaining_additive
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    ∃ A : ScalarSymmetricAtomlessAdditiveProfile κ,
      A.noiseSecondMoment = ENNReal.ofReal (scalarProfileMoment κ) := by
  obtain ⟨A, _, hm⟩ := exists_scalarProfileMoment_attaining_additive_eq_optimalLaw hκ hκ1
  exact ⟨A, hm⟩

/-- The canonical uniform, truncated-Laplace, and Laplace candidates give an
actual attaining scalar profile kernel at every endpoint and interior share. -/
theorem exists_scalarProfileMoment_attaining_kernel
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    ∃ K : ProfileKernel κ ℝ ℝ,
      (⨆ x : ℝ, ProfileKernel.scalarCenteredSecondMoment K x) =
        ENNReal.ofReal (scalarProfileMoment κ) := by
  obtain ⟨A, hA⟩ := exists_scalarProfileMoment_attaining_additive hκ hκ1
  exact ⟨A.kernel, A.worstSecondMoment_eq_noise.trans hA⟩

private theorem member_moment_lower_bound
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (A : ScalarSymmetricAtomlessAdditiveProfile κ) :
    ENNReal.ofReal (scalarProfileMoment κ) ≤ A.worstSecondMoment := by
  letI : IsProbabilityMeasure A.noise := A.probability
  rw [A.worstSecondMoment_eq_noise]
  exact additiveProfile_secondMoment_lower_bound_of_symmetric_full
    A.noise A.kernel A.additive A.symmetric A.atomless hκ hκ1

theorem scalarSymmetricAtomlessAdditiveMinimaxMoment_lower_bound
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    ENNReal.ofReal (scalarProfileMoment κ) ≤
      scalarSymmetricAtomlessAdditiveMinimaxMoment κ := by
  unfold scalarSymmetricAtomlessAdditiveMinimaxMoment
  apply le_iInf
  intro A
  exact member_moment_lower_bound hκ hκ1 A

theorem scalarSymmetricAtomlessAdditiveMinimaxMoment_eq_zero :
    scalarSymmetricAtomlessAdditiveMinimaxMoment 0 =
      ENNReal.ofReal (scalarProfileMoment 0) := by
  apply le_antisymm
  · exact iInf_le_of_le uniformCandidate (le_of_eq uniformCandidate_moment)
  · simpa using scalarSymmetricAtomlessAdditiveMinimaxMoment_lower_bound
      (κ := 0) (by norm_num) (by norm_num)

theorem scalarSymmetricAtomlessAdditiveMinimaxMoment_eq_one :
    scalarSymmetricAtomlessAdditiveMinimaxMoment 1 =
      ENNReal.ofReal (scalarProfileMoment 1) := by
  apply le_antisymm
  · exact iInf_le_of_le laplaceCandidate (le_of_eq laplaceCandidate_moment)
  · simpa using scalarSymmetricAtomlessAdditiveMinimaxMoment_lower_bound
      (κ := 1) (by norm_num) (by norm_num)

theorem scalarSymmetricAtomlessAdditiveMinimaxMoment_eq_interior
    {κ : ℝ} (hκ : 0 < κ) (hκlt : κ < 1) :
    scalarSymmetricAtomlessAdditiveMinimaxMoment κ =
      ENNReal.ofReal (scalarProfileMoment κ) := by
  apply le_antisymm
  · exact iInf_le_of_le (truncatedCandidate hκ hκlt)
      (le_of_eq (truncatedCandidate_moment hκ hκlt))
  · simpa using scalarSymmetricAtomlessAdditiveMinimaxMoment_lower_bound
      hκ.le hκlt.le

/- A single public minimax interface packages the two endpoints and the
   interior candidate while keeping the competition class explicit. -/
theorem scalarSymmetricAtomlessAdditiveMinimaxMoment_eq
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    scalarSymmetricAtomlessAdditiveMinimaxMoment κ =
      ENNReal.ofReal (scalarProfileMoment κ) := by
  by_cases hκ0 : κ = 0
  · simpa [hκ0] using scalarSymmetricAtomlessAdditiveMinimaxMoment_eq_zero
  by_cases hκone : κ = 1
  · simpa [hκone] using scalarSymmetricAtomlessAdditiveMinimaxMoment_eq_one
  have hκpos : 0 < κ := lt_of_le_of_ne hκ (Ne.symm hκ0)
  have hκlt : κ < 1 := lt_of_le_of_ne hκ1 hκone
  exact scalarSymmetricAtomlessAdditiveMinimaxMoment_eq_interior hκpos hκlt

/-! ### Explicit finite-average limits

The finite translation construction is useful only after a separate limit
argument supplies a candidate output law.  The following two wrappers keep
that argument honest: total-variation convergence to a supplied additive
profile is an assumption, and no projective limit, tightness, or existence
claim is hidden in the statement.
-/

/-- A finite translation average inherits the profile event inequality at a
supplied additive limit whenever both output laws converge in probability-TV.
The two output-law limits are kept separate because this is the form needed
for a later finite-dimensional or Følner construction. -/
theorem finiteTranslationAverage_event_le_of_probabilityTV_tendsto_additive
    {κ : ℝ} (K : ProfileKernel κ ℝ ℝ)
    {N : ℕ → ℕ} (hN : ∀ n, 0 < N n)
    (a : ∀ n, Fin (N n) → ℝ)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (A : ScalarSymmetricAtomlessAdditiveProfile κ)
    (x y : ℝ) (S : Set ℝ) (hS : MeasurableSet S)
    (hTVx : Tendsto
      (fun n => probabilityTV
        ((ProfileKernel.finiteTranslationAverage K (a n) (hN n) hκ hκ1).kernel x)
        (A.kernel.kernel x)) atTop (𝓝 0))
    (hTVy : Tendsto
      (fun n => probabilityTV
        ((ProfileKernel.finiteTranslationAverage K (a n) (hN n) hκ hκ1).kernel y)
        (A.kernel.kernel y)) atTop (𝓝 0)) :
    A.kernel.kernel x S ≤
      profileFactor κ (dist x y) * A.kernel.kernel y S +
        profileDefect κ (dist x y) := by
  let H : ℕ → ProfileKernel κ ℝ ℝ := fun n =>
    ProfileKernel.finiteTranslationAverage K (a n) (hN n) hκ hκ1
  exact (measure_affine_le_of_probabilityTV_tendsto
    (P := fun n => (H n).kernel y)
    (Q := fun n => (H n).kernel x)
    (P_lim := A.kernel.kernel y) (Q_lim := A.kernel.kernel x)
    (c := fun _ => profileFactor κ (dist x y))
    (b := fun _ => profileDefect κ (dist x y))
    (c_lim := profileFactor κ (dist x y))
    (b_lim := profileDefect κ (dist x y))
    (hP := hTVy) (hQ := hTVx)
    tendsto_const_nhds tendsto_const_nhds ENNReal.ofReal_ne_top
    (fun n B hB => (H n).profile x y B hB)) S hS

/-- Bounded profile risk converges along finite translation averages to a
supplied symmetric atomless additive profile under an explicit output-TV
assumption.  This is the risk-level companion of
`finiteTranslationAverage_event_le_of_probabilityTV_tendsto_additive`; it is
deliberately limited to bounded losses, since weak convergence alone does not
control an unbounded quadratic loss. -/
theorem finiteTranslationAverage_profileRisk_toReal_tendsto_of_output_probabilityTV_additive
    {κ : ℝ} (K : ProfileKernel κ ℝ ℝ)
    {N : ℕ → ℕ} (hN : ∀ n, 0 < N n)
    (a : ∀ n, Fin (N n) → ℝ)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (A : ScalarSymmetricAtomlessAdditiveProfile κ)
    (P : ℕ → Measure ℝ) (P_lim : Measure ℝ)
    [∀ n, IsProbabilityMeasure (P n)] [IsProbabilityMeasure P_lim]
    (loss : ℝ → ℝ≥0∞) (hloss : Measurable loss)
    (B : NNReal) (hB : ∀ z, loss z ≤ B)
    (hTV : Tendsto
      (fun n => probabilityTV
        ((P n).bind
          (ProfileKernel.finiteTranslationAverage K (a n) (hN n) hκ hκ1).kernel)
        (P_lim.bind A.kernel.kernel)) atTop (𝓝 0)) :
    Tendsto
      (fun n => (profileRisk
        (ProfileKernel.finiteTranslationAverage K (a n) (hN n) hκ hκ1)
        (P n) loss).toReal)
      atTop (𝓝 (profileRisk A.kernel P_lim loss).toReal) := by
  exact profileRisk_toReal_tendsto_of_varying_output_probabilityTV
    (K := fun n => ProfileKernel.finiteTranslationAverage K (a n) (hN n) hκ hκ1)
    (K_lim := A.kernel) P P_lim loss hloss B hB hTV

/-! ## The full scalar profile class

Manuscript: `thm:line-profile-minimax`, `eq:line-profile-minimax`.
The competition here includes all scalar Markov profile kernels.
-/

/-- Every scalar profile kernel, including non-additive kernels and infinite
risk kernels, obeys the sharp scalar lower bound. -/
theorem scalarProfile_worstSecondMoment_lower_bound
    {κ : ℝ} (K : ProfileKernel κ ℝ ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    ENNReal.ofReal (scalarProfileMoment κ) ≤
      ⨆ x : ℝ, ProfileKernel.scalarCenteredSecondMoment K x := by
  let C := ⨆ x : ℝ, ProfileKernel.scalarCenteredSecondMoment K x
  by_cases hC : C = ∞
  · change ENNReal.ofReal (scalarProfileMoment κ) ≤ C
    rw [hC]
    exact le_top
  obtain ⟨μ, A, hA, hmoment⟩ :=
    K.exists_additiveProfile_of_finite_worstSecondMoment hκ hκ1 C hC le_rfl
  exact (additiveProfile_secondMoment_lower_bound_of_symmetrization
    (μ : Measure ℝ) A hA hκ hκ1).trans hmoment

/-- Minimax quadratic risk over every scalar profile kernel. -/
def scalarProfileMinimaxMoment (κ : ℝ) : ℝ≥0∞ :=
  ⨅ K : ProfileKernel κ ℝ ℝ, ⨆ x : ℝ, ProfileKernel.scalarCenteredSecondMoment K x

/-- The full scalar profile minimax identity, with both endpoint shares and
all non-additive Markov competitors retained. -/
theorem scalarProfileMinimaxMoment_eq {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    scalarProfileMinimaxMoment κ = ENNReal.ofReal (scalarProfileMoment κ) := by
  apply le_antisymm
  · obtain ⟨K, hK⟩ := exists_scalarProfileMoment_attaining_kernel hκ hκ1
    exact iInf_le_of_le K hK.le
  · exact le_iInf (fun K => scalarProfile_worstSecondMoment_lower_bound K hκ hκ1)

/-- The full-class infimum is attained by an actual profile kernel. -/
theorem scalarProfileMinimaxMoment_attained {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    ∃ K : ProfileKernel κ ℝ ℝ,
      (⨆ x : ℝ, ProfileKernel.scalarCenteredSecondMoment K x) = scalarProfileMinimaxMoment κ := by
  rw [scalarProfileMinimaxMoment_eq hκ hκ1]
  exact exists_scalarProfileMoment_attaining_kernel hκ hκ1

end FormalDP
