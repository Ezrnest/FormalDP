import FormalDP.Statistics.Decision.Risk

/-!
# Measurable recovery from pairwise error bounds

Bounds for pairs of candidate explanations of the same observation
give a single measurable estimator. No measurable structure on the
index set of explanations is required. In particular unobserved
sampling fluctuations and independent release noise can enter with
different costs.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
namespace MinimumDistance
open TopologicalSpace

variable {X Y I : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [PseudoMetricSpace Y] [MeasurableSpace Y] [SeparableSpace Y] [Nonempty Y]

/-- Minimize a continuous-in-data criterion pointwise, then select
the first acceptable point of a countable dense subset of the target.
Each acceptance set is an arbitrary intersection of closed sets. -/
theorem measurable_estimator (g : I → Y) (F : I → X → ℝ)
    (hc : ∀ i, Continuous (F i)) (hn : ∀ i x, 0 ≤ F i x)
    (hd : ∀ i j x, dist (g i) (g j)^2 ≤ F i x + F j x) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : X → Y, Measurable T ∧ ∀ i x, dist (T x) (g i)^2 ≤ 4 * F i x + ε := by
  classical
  let d := denseSeq Y
  let P (x : X) (n : ℕ) := ∀ i, dist (d n) (g i)^2 ≤ 4 * F i x + ε
  have hm (n : ℕ) : MeasurableSet {x | P x n} := by
    have he : {x | P x n} = ⋂ i, {x | dist (d n) (g i)^2 ≤ 4 * F i x + ε} := by
      ext x
      simp [P]
    rw [he]
    exact (isClosed_iInter fun i =>
      isClosed_le continuous_const ((continuous_const.mul (hc i)).add continuous_const)).measurableSet
  have hp (x : X) : ∃ n, P x n := by
    cases isEmpty_or_nonempty I with
    | inl h => exact ⟨0,fun i => (h.false i).elim⟩
    | inr h =>
      let u := ⨅ i, F i x
      have hu (i : I) : u ≤ F i x := ciInf_le ⟨0,by rintro _ ⟨j,rfl⟩; exact hn j x⟩ i
      obtain ⟨j,hj⟩ := exists_lt_of_ciInf_lt (f := fun i => F i x)
        (show u < u + ε/4 by linarith)
      obtain ⟨n,h₀⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq Y) (g j)
        (Real.sqrt (ε/4)) (by positivity)
      have ht : dist (d n) (g j)^2 ≤ ε/4 := by
        rw [dist_comm,← Real.sq_sqrt (by positivity : 0 ≤ ε/4)]
        exact pow_le_pow_left₀ dist_nonneg h₀.le _
      refine ⟨n,fun i => ?_⟩
      have hx := pow_le_pow_left₀ dist_nonneg (dist_triangle (d n) (g j) (g i)) 2
      change F j x < u + ε/4 at hj
      nlinarith [hd j i x,hu i,sq_nonneg (dist (d n) (g j) - dist (g j) (g i))]
  exact ⟨fun x => d (Nat.find (hp x)),(measurable_of_countable d).comp (measurable_find hp hm),
    fun i x => Nat.find_spec (hp x) i⟩

end MinimumDistance

namespace MinimumDistance
open TopologicalSpace
variable {X Y Θ : Type*} [NormedAddCommGroup X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [NormedAddCommGroup Y] [MeasurableSpace Y] [SeparableSpace Y]

/-- A deterministic decoder with separate allowances for sampling
and perturbation errors. The decoder sees only their sum with the
unknown population statistic. -/
theorem two_errors (U : Set Θ) (ψ : Θ → Y) (m : Θ → X)
    (S D : X → ℝ) (hc : Continuous D) (hs : ∀ x, 0 ≤ S x) (hd : ∀ x, 0 ≤ D x)
    {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h : ∀ θ ∈ U, ∀ η ∈ U, ∀ x y z w,
      m θ + x + y = m η + z + w →
      ‖ψ θ - ψ η‖^2 ≤ A * (B + S x + D y) + A * (B + S z + D w))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : X → Y, Measurable T ∧ ∀ θ ∈ U, ∀ x y,
      ‖T (m θ + x + y) - ψ θ‖^2 ≤ 4 * (A * (B + S x + D y)) + ε := by
  let F (i : U × X) (z : X) :=
    A * (B + S i.2 + D (z - (m i.1.val + i.2)))
  have ht (i : U × X) : Continuous (F i) := by unfold F; fun_prop
  have hn (i : U × X) (z : X) : 0 ≤ F i z :=
    mul_nonneg ha (add_nonneg (add_nonneg hb (hs _)) (hd _))
  have hu (i j : U × X) (z : X) :
      dist (ψ i.1.val) (ψ j.1.val)^2 ≤ F i z + F j z := by
    rw [dist_eq_norm]
    exact h _ i.1.property _ j.1.property _ _ _ _ (by abel)
  obtain ⟨T,hm,hl⟩ := measurable_estimator (fun i : U × X => ψ i.1.val) F ht hn hu hε
  refine ⟨T,hm,fun θ hθ x y => ?_⟩
  simpa only [dist_eq_norm,F,add_sub_cancel_left] using hl (⟨θ,hθ⟩,x) (m θ + x + y)

end MinimumDistance
end FormalDP
end
