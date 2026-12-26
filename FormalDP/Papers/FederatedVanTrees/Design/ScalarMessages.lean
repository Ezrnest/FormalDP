import FormalDP.Papers.FederatedVanTrees.Design.DirectionalDesign
import FormalDP.Papers.FederatedVanTrees.Protocol.OneRound
import FormalDP.PrivateStatistics.Mechanisms.GaussianMeanMoments

/-!
# Scalar messages for directional binary observations

Each client releases a noisy scalar average. The weighted sum is formed
in arbitrary directions, so a change of basis or an inverse information
matrix may be applied before the final (possibly nonlinear) readout.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
namespace Directional
variable {ι : Type*} [Fintype ι] {p d : ℕ} {n : ι → ℕ} {ρ : ι → ℝ}
    {b D : ℝ} (f : Bool → ℝ)

def scalar (x : Bool) : E 1 := WithLp.toLp 2 fun _ => f x

def release (D : ℝ) (n : ℕ) (ρ : ℝ) : Mechanism Bool (E 1) n :=
  privateAverage (scalar f) (measurable_of_countable _) D n ρ

theorem private_release (hD : 0 ≤ D) (hd : ∀ x y, |f x - f y| ≤ D)
    (n : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) : IsZCDP (release f D n ρ) ρ := by
  apply privateAverage_zcdp _ hD _ n hρ
  intro x y
  apply (sq_le_sq₀ (norm_nonneg _) hD).mp
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_unique]
  exact sq_le_sq.mpr ((hd x y).trans (le_abs_self D))

theorem release_moments (hD : D^2 = 2 * b) {μ : Measure Bool} [IsProbabilityMeasure μ]
    {m : ℝ} (h : MeanVariance μ f m 1) (N : ℕ) (β : ℝ) :
    MeanVariance ((iidLaw μ N).bind (release f D N β).kernel)
      (fun z => weight b N β * z 0) (weight b N β * m) (weight b N β) := by
  apply privateAverage_weighted _ 0 h
  by_cases hp : 0 < N ∧ 0 < β
  · refine Or.inr ⟨hp.1,hp.2,?_⟩
    rw [weight, ite_eq_left hp, hD]
    obtain ⟨hn,hb⟩ := hp
    congr 2
    field_simp
  · exact Or.inl (ite_eq_right hp)

def combine (u : ι → E p) (w y : ι → ℝ) : E p := ∑ i, (w i * y i) • u i

def summary (u : ι → E p) (w : ι → ℝ) (z : ι → E 1) := combine u w (fun i => z i 0)

theorem measurable_summary (u : ι → E p) (w : ι → ℝ) : Measurable (summary u w) := by
  unfold summary combine
  fun_prop

theorem summary_risk (P : ι → Measure (E 1)) [∀ i, IsProbabilityMeasure (P i)]
    (u : ι → E p) (w m : ι → ℝ)
    (h : ∀ i, MeanVariance (P i) (fun z => w i * z 0) (w i * m i) (w i)) :
    (∫⁻ z, ENNReal.ofReal (‖summary u w z - combine u w m‖^2) ∂Measure.pi P) ≤
      ENNReal.ofReal (design u w).trace := by
  have he : (design u w).trace = ∑ j : Fin p, ∑ i, (u i j)^2 * w i := by
    rw [design_trace, Finset.sum_comm]
    simp only [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, mul_comm]
  rw [he]
  apply MeanVariance.vector_risk
  intro j
  simp only [summary, combine, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
  simpa only [mul_comm (u _ j)] using MeanVariance.weighted_pi h (fun i => u i j)


variable [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- An explicit noninteractive mechanism for any binary model. A
pointwise error comparison suffices for the last deterministic map. -/
theorem scalar_achieves (hD : 0 ≤ D) (hd : ∀ x y, |f x - f y| ≤ D) (hb : D^2 = 2 * b)
    (n : ι → ℕ) (hρ : ∀ i, 0 ≤ ρ i)
    {Θ : Type*} (U : Set Θ) (μ : Θ → ι → Measure Bool) [∀ θ i, IsProbabilityMeasure (μ θ i)]
    (ψ : Θ → E d) (m : Θ → ι → ℝ)
    (hm : ∀ θ ∈ U, ∀ i, MeanVariance (μ θ i) f (m θ i) 1)
    (u : ι → E p) (T : E p → E d) (hT : Measurable T) {c : ℝ} (hc : 0 ≤ c)
    (hl : ∀ θ ∈ U, ∀ y, ‖T y - ψ θ‖^2 ≤
      c * ‖y - combine u (fun i => weight b (n i) (ρ i)) (m θ)‖^2) :
    OneRound.Achieves (X := fun _ => Bool) (E 1) n ρ U (fun θ i => iidLaw (μ θ i) (n i)) ψ
      (ENNReal.ofReal (c * (design u (fun i => weight b (n i) (ρ i))).trace)) := by
  let w := fun i => weight b (n i) (ρ i)
  let K := fun i => release f D (n i) (ρ i)
  have hk : ∀ i, IsZCDP (K i) (ρ i) := fun i => private_release f hD hd _ (hρ i)
  apply OneRound.achieves K hk (T ∘ summary u w) (hT.comp (measurable_summary u w))
  intro θ hθ
  let P := fun i => (iidLaw (μ θ i) (n i)).bind (K i).kernel
  have he := summary_risk P u w (m θ) (fun i => release_moments f hb (hm θ hθ i) _ _)
  rw [ENNReal.ofReal_mul hc]
  refine le_trans ?_ (mul_le_mul_right he (ENNReal.ofReal c))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro z
  dsimp only
  rw [← ENNReal.ofReal_mul hc]
  exact ENNReal.ofReal_le_ofReal (hl θ hθ (summary u w z))

/-- The achieved risk also bounds the unrestricted interactive minimax value. -/
theorem upper (hD : 0 ≤ D) (hd : ∀ x y, |f x - f y| ≤ D) (hb : D^2 = 2 * b)
    (n : ι → ℕ) (hρ : ∀ i, 0 ≤ ρ i)
    {Θ : Type*} (U : Set Θ) (μ : Θ → ι → Measure Bool) [∀ θ i, IsProbabilityMeasure (μ θ i)]
    (ψ : Θ → E d) (m : Θ → ι → ℝ)
    (hm : ∀ θ ∈ U, ∀ i, MeanVariance (μ θ i) f (m θ i) 1)
    (u : ι → E p) (T : E p → E d) (hT : Measurable T) {c : ℝ} (hc : 0 ≤ c)
    (hl : ∀ θ ∈ U, ∀ y, ‖T y - ψ θ‖^2 ≤
      c * ‖y - combine u (fun i => weight b (n i) (ρ i)) (m θ)‖^2) :
    federatedMinimaxRisk (X := fun _ => Bool) n ρ U (fun θ i => iidLaw (μ θ i) (n i)) ψ ≤
      ENNReal.ofReal (c * (design u (fun i => weight b (n i) (ρ i))).trace) :=
  (scalar_achieves f hD hd hb n hρ U μ ψ m hm u T hT hc hl).minimax_le

end Directional
end FormalDP
end
