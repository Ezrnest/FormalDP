import FormalDP.PrivateStatistics.ProfileKernelLimit
import FormalDP.Privacy.ProfileFromLaws
import FormalDP.Probability.WeakApproximation

/-! Actual extension of a profile-law family from a dense input set. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
namespace FormalDP
variable {E Z : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [MeasurableSpace Z]

/-- Dense inputs admit actual approximating sequences, without any output law. -/
theorem denseInput_exists_sequence {D : Set E} (hD : Dense D) (x : E) :
    ∃ u : ℕ → D, Tendsto (fun n => (u n : E)) atTop (𝓝 x) := by
  let r : ℕ → ℝ := fun n => ((n + 1 : ℕ) : ℝ)⁻¹
  have hrpos (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  choose u hu hdist using fun n => hD.exists_dist_lt x (hrpos n)
  refine ⟨fun n => ⟨u n, hu n⟩, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa only [r, Function.comp_def] using
      (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  apply squeeze_zero' (Eventually.of_forall (fun n => dist_nonneg))
    (Eventually.of_forall (fun n => ?_)) hr
  simpa only [dist_comm] using (hdist n).le

/-- Dense profile laws along any convergent input sequence are TV-Cauchy.
There is no supplied ambient kernel in this assertion. -/
theorem denseProfileLaws_approximant_probabilityTVCauchy
    {κ : ℝ} {D : Set E} (law : D → ProbabilityMeasure Z)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hp : ∀ x y : D, ∀ A : Set Z, MeasurableSet A →
      (law x : Measure Z) A ≤ profileFactor κ (dist (x : E) (y : E)) *
        (law y : Measure Z) A + profileDefect κ (dist (x : E) (y : E)))
    (u : ℕ → D) (x : E) (hu : Tendsto (fun n => (u n : E)) atTop (𝓝 x)) :
    probabilityTVCauchy (fun n => law (u n)) := by
  have hpairs : Tendsto (fun p : ℕ × ℕ => ((u p.1 : E), (u p.2 : E)))
      (atTop ×ˢ atTop) (𝓝 (x, x)) :=
    (hu.comp tendsto_fst).prodMk_nhds (hu.comp tendsto_snd)
  have hd : Tendsto (fun p : ℕ × ℕ => dist (u p.1 : E) (u p.2 : E))
      (atTop ×ˢ atTop) (𝓝 0) := by
    simpa [Function.comp_def] using (continuous_dist.tendsto (x, x)).comp hpairs
  have hΩ : Tendsto (fun p : ℕ × ℕ => ENNReal.ofReal
      (dpProfileOmega κ (dist (u p.1 : E) (u p.2 : E))))
      (atTop ×ˢ atTop) (𝓝 0) := by
    have hh := ((dpProfileOmega_continuous κ).tendsto 0).comp hd
    simpa [Function.comp_def, dpProfileOmega, dpProfilePhi_zero] using
      ENNReal.tendsto_ofReal hh
  have htv : Tendsto (fun p : ℕ × ℕ =>
      probabilityTV (law (u p.1) : Measure Z) (law (u p.2) : Measure Z))
      (atTop ×ˢ atTop) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hΩ
      (fun _ => bot_le) (fun p => profileLaws_probabilityTV_le law hκ hκ1 hp (u p.1) (u p.2))
  intro ε hε
  exact (htv.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hε))).curry

/-- TV limits of the dense laws determine their own Borel Markov kernel.
The caller does not supply a measurable kernel or event-measurability proof. -/
def DenseProfileKernelExtension.ofLawLimits [BorelSpace E]
    {κ : ℝ} {D : Set E} (hD : Dense D) (law : D → ProbabilityMeasure Z)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hp : ∀ x y : D, ∀ A : Set Z, MeasurableSet A →
      (law x : Measure Z) A ≤ profileFactor κ (dist (x : E) (y : E)) *
        (law y : Measure Z) A + profileDefect κ (dist (x : E) (y : E)))
    (u : E → ℕ → D) (hu : ∀ x, Tendsto (fun n => (u x n : E)) atTop (𝓝 x))
    (L : E → ProbabilityMeasure Z)
    (hL : ∀ x, Tendsto (fun n => probabilityTV (law (u x n) : Measure Z)
      (L x : Measure Z)) atTop (𝓝 0)) : DenseProfileKernelExtension (E := E) (Z := Z) κ D := by
  have hprofile (x y : E) (A : Set Z) (hA : MeasurableSet A) :
      (L x : Measure Z) A ≤ profileFactor κ (dist x y) * (L y : Measure Z) A +
        profileDefect κ (dist x y) := by
    have hdist : Tendsto (fun n => dist (u x n : E) (u y n : E)) atTop (𝓝 (dist x y)) :=
      (continuous_dist.tendsto (x, y)).comp ((hu x).prodMk_nhds (hu y))
    have hparam : Tendsto (fun n => (κ, dist (u x n : E) (u y n : E)))
        atTop (𝓝 (κ, dist x y)) := tendsto_const_nhds.prodMk_nhds hdist
    have hc := (profileFactor_continuous_pair.tendsto (κ, dist x y)).comp hparam
    have hb := (profileDefect_continuous_pair.tendsto (κ, dist x y)).comp hparam
    exact measure_affine_le_of_probabilityTV_tendsto
      (P := fun n => (law (u y n) : Measure Z))
      (Q := fun n => (law (u x n) : Measure Z))
      (P_lim := (L y : Measure Z)) (Q_lim := (L x : Measure Z))
      (c := fun n => profileFactor κ (dist (u x n : E) (u y n : E)))
      (b := fun n => profileDefect κ (dist (u x n : E) (u y n : E)))
      (c_lim := profileFactor κ (dist x y)) (b_lim := profileDefect κ (dist x y))
      (hL y) (hL x) hc hb ENNReal.ofReal_ne_top
      (fun n A hA => hp (u x n) (u y n) A hA) A hA
  let K := ProfileKernel.ofLaws L hκ hκ1 hprofile
  have hdense (d : D) : L d = law d := by
    apply probabilityMeasure_eq_of_probabilityTV_tendsto (hL d)
    have hdist : Tendsto (fun n => dist (u d n : E) (d : E)) atTop (𝓝 0) := by
      simpa using (hu d).dist (tendsto_const_nhds (x := (d : E)))
    have hΩ : Tendsto (fun n => ENNReal.ofReal (dpProfileOmega κ (dist (u d n : E) (d : E))))
        atTop (𝓝 0) := by
      have hh := ((dpProfileOmega_continuous κ).tendsto 0).comp hdist
      simpa [Function.comp_def, dpProfileOmega, dpProfilePhi_zero] using ENNReal.tendsto_ofReal hh
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hΩ
      (fun _ => bot_le) (fun n => profileLaws_probabilityTV_le law hκ hκ1 hp (u d n) d)
  exact {
    dense := hD
    law := law
    profile := hp
    kernel := K.kernel
    markov := K.markov
    limitLaw := L
    kernel_eq_limitLaw := fun x => rfl
    approximant := u
    approximant_tendsto := hu
    limit_tendsto := hL
    dense_kernel := fun d => congrArg (fun P : ProbabilityMeasure Z => (P : Measure Z)) (hdense d) }

/-- Manuscript `lem:dense-profile-extension`: construct the ambient extension
from dense laws alone, using actual completeness in event total variation. -/
def DenseProfileKernelExtension.ofDenseLaws [BorelSpace E]
    {κ : ℝ} {D : Set E} (hD : Dense D) (law : D → ProbabilityMeasure Z)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hp : ∀ x y : D, ∀ A : Set Z, MeasurableSet A →
      (law x : Measure Z) A ≤ profileFactor κ (dist (x : E) (y : E)) *
        (law y : Measure Z) A + profileDefect κ (dist (x : E) (y : E))) :
    DenseProfileKernelExtension (E := E) (Z := Z) κ D := by
  classical
  choose u hu using denseInput_exists_sequence hD
  have hc (x : E) : probabilityTVCauchy (fun n => law (u x n)) :=
    denseProfileLaws_approximant_probabilityTVCauchy law hκ hκ1 hp (u x) x (hu x)
  choose L hL using fun x =>
    probabilityMeasure_exists_probabilityTV_tendsto_of_cauchy (fun n => law (u x n)) (hc x)
  exact DenseProfileKernelExtension.ofLawLimits hD law hκ hκ1 hp u hu L hL

/-- The constructed extension retains exactly the original dense probability laws. -/
@[simp] theorem DenseProfileKernelExtension.ofDenseLaws_law [BorelSpace E]
    {κ : ℝ} {D : Set E} (hD : Dense D) (law : D → ProbabilityMeasure Z)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hp : ∀ x y : D, ∀ A : Set Z, MeasurableSet A →
      (law x : Measure Z) A ≤ profileFactor κ (dist (x : E) (y : E)) *
        (law y : Measure Z) A + profileDefect κ (dist (x : E) (y : E))) :
    (DenseProfileKernelExtension.ofDenseLaws hD law hκ hκ1 hp).law = law := rfl

/-- Existence, the full profile-TV modulus, and uniqueness of the actual
ambient Borel kernel extending the given dense laws. -/
theorem exists_unique_profileKernel_of_denseLaws [BorelSpace E]
    {κ : ℝ} {D : Set E} (hD : Dense D) (law : D → ProbabilityMeasure Z)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hp : ∀ x y : D, ∀ A : Set Z, MeasurableSet A →
      (law x : Measure Z) A ≤ profileFactor κ (dist (x : E) (y : E)) *
        (law y : Measure Z) A + profileDefect κ (dist (x : E) (y : E))) :
    ∃ K : ProfileKernel κ E Z,
      (∀ d : D, K.kernel d = (law d : Measure Z)) ∧
      (∀ x y : E, probabilityTV (K.kernel x) (K.kernel y) ≤
        ENNReal.ofReal (dpProfileOmega κ (dist x y))) ∧
      (∀ L : ProfileKernel κ E Z,
        (∀ d : D, L.kernel d = (law d : Measure Z)) → L.kernel = K.kernel) := by
  let H := DenseProfileKernelExtension.ofDenseLaws hD law hκ hκ1 hp
  have he (d : D) : H.toProfileKernel.kernel d = (law d : Measure Z) := H.dense_kernel d
  refine ⟨H.toProfileKernel, he, H.toProfileKernel.probabilityTV_le_profileOmega hκ hκ1, ?_⟩
  intro L hL
  apply L.eq_of_eq_on_dense H.toProfileKernel hκ hκ1 hD
  intro d hd
  exact (hL ⟨d, hd⟩).trans (he ⟨d, hd⟩).symm

/-- Identify another sequence along the same dense-law subsequence, by a
vanishing outer approximation error. No parameter-dependent subsequence is
extracted. -/
theorem DenseProfileKernelExtension.weak_tendsto_of_dense_approximation
    [PseudoMetricSpace Z] [BorelSpace Z]
    {κ : ℝ} {D : Set E} (H : DenseProfileKernelExtension (Z := Z) κ D)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (P : ℕ → ProbabilityMeasure Z) (Q : D → ℕ → ProbabilityMeasure Z)
    (hQ : ∀ d, Tendsto (Q d) atTop (𝓝 (H.law d)))
    (u : ℕ → D) (x : E) (hu : Tendsto (fun j => (u j : E)) atTop (𝓝 x))
    (ε : ℕ → ℝ) (hε_nonneg : ∀ j, 0 ≤ ε j) (hε : Tendsto ε atTop (𝓝 0))
    (hTV : ∀ j, limsup (fun n => probabilityTV
      (P n : Measure Z) (Q (u j) n : Measure Z)) atTop ≤ ENNReal.ofReal (ε j)) :
    Tendsto P atTop (𝓝 (H.limitLaw x)) := by
  have htv : Tendsto (fun j => probabilityTV
      (H.law (u j) : Measure Z) (H.limitLaw x : Measure Z)) atTop (𝓝 0) := by
    have h := H.toProfileKernel.probabilityTV_tendsto_zero_of_tendsto
      hκ hκ1 (fun j => (u j : E)) x hu
    change Tendsto (fun j => probabilityTV (H.kernel (u j)) (H.kernel x))
      atTop (𝓝 0) at h
    simpa only [H.dense_kernel, H.kernel_eq_limitLaw] using h
  have hweak : Tendsto (fun j => H.law (u j)) atTop (𝓝 (H.limitLaw x)) := by
    apply probabilityMeasure_tendsto_of_varying_probabilityTV
      (fun _ => H.limitLaw x) (fun j => H.law (u j)) (H.limitLaw x) tendsto_const_nhds
    simpa only [probabilityTV_symm] using htv
  exact probabilityMeasure_tendsto_of_double_weak_approximation_of_limsup
    P (fun j => Q (u j)) (fun j => H.law (u j)) (H.limitLaw x)
    ε hε_nonneg hε hweak (fun j => hQ (u j)) hTV

end FormalDP
