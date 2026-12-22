import FormalDP.Statistics.VanTrees.TestIntegration
import FormalDP.Statistics.VanTrees.Functional
import FormalDP.Statistics.DensityModels.RegularExperiment

/-!
# Van Trees with a likelihood regular only inside the prior support

Use the density derivative at positive prior mass. At a zero of a C¹
nonnegative prior its derivative is zero. A parameter bound for each
observation slice suffices there. The bound can depend arbitrarily on the
observation, with no integrable envelope or regularity of the extension.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
open Filter Topology
namespace RegularExperiment
variable {p : ℕ} {U : Set (E p)} {Y : Type*} [MeasurableSpace Y]
    (M : RegularExperiment U Y)

/-- Almost every likelihood slice is bounded where the prior is positive. -/
def BoundedOnPrior (q : E p → ℝ≥0) : Prop :=
  ∀ᵐ y ∂M.ref, ∃ C : ℝ≥0, ∀ θ, q θ ≠ 0 → M.density θ y ≤ C

/-- Finite heterogeneous products inherit slice bounds, even if the
respective reference measures are infinite. -/
theorem independent_bounded {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (F : ∀ i, RegularExperiment U (X i))
    {q : E p → ℝ≥0} (h : ∀ i, (F i).BoundedOnPrior q) :
    (independent F).BoundedOnPrior q := by
  unfold BoundedOnPrior at h
  have he (i) : ∀ᵐ y ∂Measure.pi (fun i => (F i).ref),
      ∃ C : ℝ≥0, ∀ θ, q θ ≠ 0 → (F i).density θ (y i) ≤ C :=
    (Measure.quasiMeasurePreserving_eval (fun j => (F j).ref) i).ae (h i)
  unfold BoundedOnPrior
  filter_upwards [ae_all_iff.mpr he] with y hy
  choose C hC using hy
  exact ⟨∏ i, C i, fun θ hθ => Finset.prod_le_prod' fun i _ => hC i θ hθ⟩

variable (q : E p → ℝ≥0)
    [IsProbabilityMeasure (volume.withDensity (fun θ => (q θ : ℝ≥0∞)))]
    (hc : ContDiff ℝ 1 (fun θ => (q θ : ℝ)))
    (hI : Integrable (fun θ => ‖gradient (fun x => (q x : ℝ)) θ‖^2 / (q θ : ℝ)) volume)
local notation "πq" => Measure.withDensity volume (fun θ => (q θ : ℝ≥0∞))
local notation "rπ" => c1PriorScore q hc hI

/-- Derivative of the joint density at all parameter values, including
the boundary. The arbitrary likelihood values at zero prior mass do not
enter the proof. -/
theorem prior_density_deriv (hs : Function.support q ⊆ U) (hb : M.BoundedOnPrior q) :
    ∀ᵐ y ∂M.ref, ∀ θ b, HasLineDerivAt ℝ (fun x => ((q x * M.density x y : ℝ≥0) : ℝ))
      (((q θ * M.density θ y : ℝ≥0) : ℝ) * ⟪(rπ).toFun θ + (M.score θ).toFun y,b⟫) θ b := by
  filter_upwards [hb] with y hy
  obtain ⟨C,hC⟩ := hy
  intro θ b
  have hd : HasLineDerivAt ℝ (fun x => (q x : ℝ)) ((q θ : ℝ) * ⟪(rπ).toFun θ,b⟫) θ b :=
    prior_gradient_lineDeriv q _ (priorLogScore_hasGradient q hc) θ b
  by_cases hz : q θ = 0
  · let g (t : E p) := if q t = 0 then 0 else (M.density t y : ℝ)
    have hg (t) : ‖g t‖ ≤ (C : ℝ) := by
      by_cases ht : q t = 0
      · simp [g, ht]
      · simpa [g, ht] using hC t ht
    have he : (fun x => ((q x * M.density x y : ℝ≥0) : ℝ)) = fun x => (q x : ℝ) * g x := by
      ext t
      by_cases ht : q t = 0 <;> simp [g, ht]
    rw [he]
    simp only [hz, NNReal.coe_zero, zero_mul] at hd ⊢
    exact hasLineDerivAt_mul_bounded_zero hd (by rw [hz]; rfl) hg
  exact bayes_product_density_hasLineDeriv q (fun t => M.density t y) (rπ).toFun
    (fun t => (M.score t).toFun y) θ b hd (M.deriv θ (hs hz) y b)

/-- Assumption 1(i)–(vi) with bounded parameter slices yields the
integrated score condition before any transcript is produced. -/
theorem bayes_identity (hs : Function.support q ⊆ U) (hb : M.BoundedOnPrior q)
    (ht : Integrable (fun θ => Matrix.trace (operatorMatrix p (fisherInformation (M.score θ)))) πq) :
    BayesScoreIdentity M.law (rπ) M.score := by
  intro φ hφ C hC b
  let Z := bayesScore M.law (rπ) _
    (experimentScore_memLp_of_integrable_trace M.law M.score M.measurable_score.aestronglyMeasurable ht)
    (Eventually.of_forall fun θ => (M.score θ).centered)
  let w (z : E p × Y) := q z.1 * M.density z.1 z.2
  have hq := measurable_coe_nnreal_real_iff.mp hc.continuous.measurable
  have hw : Measurable w := (hq.comp measurable_fst).mul M.measurable_density
  let T (y : Y) : E 1 := WithLp.toLp 2 (fun _ => φ y)
  let a := EuclideanSpace.basisFun (Fin 1) ℝ 0
  have he : MemLp (fun z : E p × Y => ⟪T z.2 - (0 : E 1),a⟫) 2 (πq ⊗ₘ M.law) := by
    simp only [sub_zero, a, EuclideanSpace.inner_basisFun_real, T]
    exact MemLp.of_bound (hφ.comp measurable_snd).aestronglyMeasurable C
      (Eventually.of_forall fun z => hC z.2)
  have heq := density_functional_error_score_moment w hw.aemeasurable
    (bayes_product_density_law M.law q hq M.density M.measurable_density M.withDensity)
    Z.toFun Z.memLp (fun _ => (0 : E 1))
    (Eventually.of_forall fun _ _ _ => differentiableAt_const _)
    (by simp) T a b he ((M.prior_density_deriv q hc hI hs hb).mono fun _ hy θ => hy θ b)
  refine Eq.trans (Measure.integral_compProd
    (boundedTest_jointScore_integrable M.law Z.memLp φ hφ C hC b)).symm ?_
  simp only [sub_zero, a, EuclideanSpace.inner_basisFun_real, T] at heq
  simpa using heq


end RegularExperiment
end FormalDP
end
