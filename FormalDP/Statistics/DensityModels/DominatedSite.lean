import FormalDP.Probability.IndependentRecords
import FormalDP.Statistics.DensityModels.DominatedFamily

/-!
# From site Fisher information to individual record scores

For a finite product of densities, a finite second moment of the
aggregate log gradient suffices. We first recover measurability on
the interior from the observation slices. Then each individual log
gradient is in L² by independent coordinate replacement.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology Classical
namespace FormalDP

variable {p : ℕ} {Θ : Set (E p)}

/-- Almost-everywhere differentiability at one interior point and
measurability of each slice suffice for a measurable gradient version.
No topology on the observation space is needed. -/
theorem ae_parameter_gradient {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} {θ : E p} (hθ : θ ∈ interior Θ)
    (f : E p → Y → ℝ) (hf : ∀ t ∈ Θ, Measurable (f t))
    (hd : ∀ᵐ y ∂μ, DifferentiableAt ℝ (fun t => f t y) θ) :
    AEStronglyMeasurable (fun y => gradient (fun t => f t y) θ) μ := by
  let g (y : Y) := gradient (fun t => f t y) θ
  change AEStronglyMeasurable (fun y => WithLp.toLp 2 (fun i : Fin p => g y i)) μ
  refine ((PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable
    (aemeasurable_pi_lambda fun i => ?_)).aestronglyMeasurable
  let b := EuclideanSpace.basisFun (Fin p) ℝ i
  let h (t : ℝ) (y : Y) :=
    if θ + t • b ∈ Θ then t⁻¹ • (f (θ + t • b) y - f θ y) else 0
  have hm (t : ℝ) : Measurable (h t) := by
    by_cases ht : θ + t • b ∈ Θ
    · simp only [h, ite_eq_left ht]
      exact measurable_const.fun_smul ((hf _ ht).fun_sub (hf _ (interior_subset hθ)))
    · simp only [h, ite_eq_right ht, measurable_const]
  refine aemeasurable_of_tendsto_metrizable_ae (f := h) (𝓝[≠] (0 : ℝ))
    (fun t => (hm t).aemeasurable) ?_
  have hu : ∀ᶠ t : ℝ in 𝓝[≠] 0, θ + t • b ∈ Θ := by
    have hc : Continuous (fun t : ℝ => θ + t • b) := by fun_prop
    apply (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
    simpa using mem_interior_iff_mem_nhds.mp hθ
  filter_upwards [hd] with y hy
  have ha : HasDerivAt (fun t : ℝ => f (θ + t • b) y) (g y i) 0 := by
    simpa only [HasLineDerivAt, InnerProductSpace.toDual_apply_apply, b,
      EuclideanSpace.inner_basisFun_real, g] using hy.hasGradientAt.hasFDerivAt.hasLineDerivAt b
  apply ha.tendsto_slope_zero.congr'
  filter_upwards [hu] with t ht
  simp [h, ht]


/-- The density, normalization and interchange hypotheses at a site.
The dominating measures may differ and need not be sigma-finite.
Information finiteness is imposed separately on the sum of the scores. -/
structure DominatedSite (Θ : Set (E p)) {ι : Type*} (D : ι → Type*)
    [∀ i, MeasurableSpace (D i)] where
  ref : (i : ι) → Measure (D i)
  density : (i : ι) → E p → D i → ℝ≥0
  measurable : ∀ i θ, θ ∈ Θ → Measurable (density i θ)
  probability : ∀ i θ, θ ∈ Θ →
    IsProbabilityMeasure ((ref i).withDensity (fun y => (density i θ y : ℝ≥0∞)))
  smooth : ∀ i, ∀ᵐ y ∂ref i, ContDiffOn ℝ 1 (fun θ => (density i θ y : ℝ)) Θ
  interchange : ∀ i θ, θ ∈ interior Θ →
    HasGradientAt (fun x => ∫ y, (density i x y : ℝ) ∂ref i)
      (∫ y, gradient (fun x => (density i x y : ℝ)) θ ∂ref i) θ

namespace DominatedSite

variable {ι : Type*} {D : ι → Type*} [∀ i, MeasurableSpace (D i)]
    (M : DominatedSite Θ D)

def recordLaw (θ : E p) (i : ι) : Measure (D i) :=
  (M.ref i).withDensity (fun y => (M.density i θ y : ℝ≥0∞))

def recordGradient (θ : E p) (i : ι) (y : D i) :=
  gradient (fun x => Real.log (M.density i x y : ℝ)) θ

theorem gradient_measurable {θ : E p} (hθ : θ ∈ interior Θ) (i : ι) :
    AEStronglyMeasurable (M.recordGradient θ i) (M.recordLaw θ i) := by
  apply ae_parameter_gradient hθ (fun x y => Real.log (M.density i x y : ℝ))
    (fun x hx => (M.measurable i x hx).coe_nnreal_real.log)
  apply (ae_withDensity_iff (M.measurable i θ (interior_subset hθ)).coe_nnreal_ennreal).mpr
  filter_upwards [M.smooth i] with y hy hn
  have hd := hy.differentiableOn_one.differentiableAt (mem_interior_iff_mem_nhds.mp hθ)
  exact hd.log (by exact_mod_cast hn)

variable [Fintype ι]

def law (θ : E p) := Measure.pi (M.recordLaw θ)

def gradientSum (θ : E p) (x : ∀ i, D i) := ∑ i, M.recordGradient θ i (x i)

/-- The site matrix is defined by the second moments of the actual
sum of the raw scores. -/
def information (θ : E p) := scoreInformation (M.law θ) (M.gradientSum θ)

def HasFiniteInformation : Prop :=
  ∀ θ ∈ interior Θ, FiniteFisher (M.law θ) (M.gradientSum θ)

private theorem record_memLp_of_measurable {θ : E p} (hθ : θ ∈ Θ)
    (hm : ∀ i, AEStronglyMeasurable (M.recordGradient θ i) (M.recordLaw θ i))
    (h : FiniteFisher (M.law θ) (M.gradientSum θ)) (i : ι) :
    MemLp (M.recordGradient θ i) 2 (M.recordLaw θ i) := by
  letI (j : ι) : IsProbabilityMeasure (M.recordLaw θ j) :=
    M.probability j θ hθ
  have hm : AEStronglyMeasurable (M.gradientSum θ) (M.law θ) :=
    Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
      (hm j).comp_measurePreserving (measurePreserving_eval _ j)
  exact (memLp_two_independent_sum_iff (M.recordLaw θ) (M.recordGradient θ)).mp
    ((memLp_two_iff_integrable_sq_norm hm).mpr h.integrable_norm_sq) i

/-- Recover all individual record second moments from the diagonal
moments of the client matrix. -/
theorem record_memLp {θ : E p} (hθ : θ ∈ interior Θ)
    (h : FiniteFisher (M.law θ) (M.gradientSum θ)) (i : ι) :
    MemLp (M.recordGradient θ i) 2 (M.recordLaw θ i) :=
  M.record_memLp_of_measurable (interior_subset hθ) (M.gradient_measurable hθ) h i

variable (h : M.HasFiniteInformation)

/-- Construct the record likelihoods without separate local moment assumptions. -/
def record (i : ι) : DominatedFamily Θ (D i) where
  ref := M.ref i
  density := M.density i
  measurable := M.measurable i
  probability := M.probability i
  smooth := M.smooth i
  interchange := M.interchange i
  finite := by
    intro θ hθ j
    simpa only [EuclideanSpace.inner_basisFun_real,recordGradient,recordLaw] using
      ((M.record_memLp hθ (h θ hθ) i).inner_const (𝕜 := ℝ)
        (EuclideanSpace.basisFun (Fin p) ℝ j)).integrable_sq


theorem record_law (θ : E p) (i : ι) : (M.record h i).law θ = M.recordLaw θ i := rfl

theorem record_gradient (θ : E p) (i : ι) :
    (M.record h i).logGradient θ = M.recordGradient θ i := rfl

/-- At a regular boundary point it suffices to have the original mean
identities of the raw scores and finite site information. -/
theorem regularAt_of_site {θ : E p} (hθ : θ ∈ Θ)
    (hi : ∀ i, Integrable (M.recordGradient θ i) (M.recordLaw θ i))
    (hc : ∀ i, ∫ y, M.recordGradient θ i y ∂M.recordLaw θ i = 0)
    (hf : FiniteFisher (M.law θ) (M.gradientSum θ)) (i : ι) :
    (M.record h i).RegularAt θ :=
  ⟨hθ, M.record_memLp_of_measurable hθ (fun j => (hi j).aestronglyMeasurable) hf i, hc i⟩

theorem information_eq_sum_at {θ : E p} (hr : ∀ i, (M.record h i).RegularAt θ) :
    M.information θ = ∑ i, (M.record h i).information θ := by
  letI (i : ι) : IsProbabilityMeasure (M.recordLaw θ i) :=
    M.probability i θ (hr i).mem
  let s (i) := (M.record h i).pointScore (hr i)
  have he : fisherInformation (independentScore (M.recordLaw θ) s) = M.information θ :=
    fisher_eq_scoreInformation _ Filter.EventuallyEq.rfl
  rw [← he]
  refine (independentScore_fisher (M.recordLaw θ) s).trans ?_
  exact Finset.sum_congr rfl fun i _ => (M.record h i).pointScore_fisher (hr i)

theorem information_eq_sum (hΘ : MeasurableSet Θ) {θ : E p} (hθ : θ ∈ interior Θ) :
    M.information θ = ∑ i, (M.record h i).information θ :=
  M.information_eq_sum_at h fun i => (M.record h i).regularAt_of_interior hΘ hθ

variable (F : ∀ i, DominatedFamily Θ (D i))

/-- Form an independent site from its one-record likelihoods. -/
def ofRecords : DominatedSite Θ D where
  ref i := (F i).ref
  density i := (F i).density
  measurable i := (F i).measurable
  probability i := (F i).probability
  smooth i := (F i).smooth
  interchange i := (F i).interchange

theorem ofRecords_law (θ : E p) :
    (ofRecords F).law θ = Measure.pi (fun i => (F i).law θ) := rfl

theorem ofRecords_gradient (θ : E p) (x : ∀ i, D i) :
    (ofRecords F).gradientSum θ x = ∑ i, (F i).logGradient θ (x i) := rfl

/-- The diagonal moment requirement at a client follows from the
individual score moments, even if the client has no observations. -/
theorem ofRecords_finite_at {θ : E p} (hθ : θ ∈ Θ)
    (hm : ∀ i, MemLp ((F i).logGradient θ) 2 ((F i).law θ)) :
    FiniteFisher ((ofRecords F).law θ) ((ofRecords F).gradientSum θ) := by
  letI (i : ι) : IsProbabilityMeasure ((F i).law θ) := (F i).probability θ hθ
  have hs : MemLp ((ofRecords F).gradientSum θ) 2 ((ofRecords F).law θ) :=
    (memLp_two_independent_sum_iff (fun i => (F i).law θ)
      (fun i => (F i).logGradient θ)).mpr hm
  intro j
  simpa only [EuclideanSpace.inner_basisFun_real] using
    (hs.inner_const (𝕜 := ℝ) (EuclideanSpace.basisFun (Fin p) ℝ j)).integrable_sq

theorem ofRecords_finite : (ofRecords F).HasFiniteInformation := by
  intro θ hθ
  apply ofRecords_finite_at F (interior_subset hθ)
  intro i
  have hm : AEStronglyMeasurable ((F i).logGradient θ) ((F i).law θ) :=
    (ofRecords F).gradient_measurable hθ i
  exact (memLp_two_iff_integrable_sq_norm hm).mpr
    (FiniteFisher.integrable_norm_sq ((F i).finite θ hθ))

/-- Both transformations preserve the given references and densities. -/
theorem record_ofRecords (i : ι) :
    (ofRecords F).record (ofRecords_finite F) i = F i := rfl

theorem ofRecords_record :
    ofRecords (M.record h) = M := rfl

theorem ofRecords_information {θ : E p} (hr : ∀ i, (F i).RegularAt θ) :
    (ofRecords F).information θ = ∑ i, (F i).information θ :=
  (ofRecords F).information_eq_sum_at (ofRecords_finite F) hr

end DominatedSite
end FormalDP
end
