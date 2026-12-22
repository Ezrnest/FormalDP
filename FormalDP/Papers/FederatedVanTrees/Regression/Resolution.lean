import FormalDP.Papers.FederatedVanTrees.BayesianRisk.Rates
import FormalDP.PrivateStatistics.FederatedPreprocessing
import FormalDP.Statistics.Models.Sobolev

/-!
# A common finite-dimensional reduction for IV.8–IV.10

A richer experiment can reveal auxiliary randomness or a latent curve.
Its deterministic readout must reproduce the law of the entire record.
Each site can use a different lift. The resulting minimax bound concerns
the original observations and arbitrary Borel decisions in real L².
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
open CosinePrior FedRate

namespace Resolution

universe u

structure Lift {p : ℕ} {Y : Type*} [MeasurableSpace Y]
    (U : Set (E p)) (ν : E p → Measure Y) (b : ℝ) where
  Z : Type u
  [meas : MeasurableSpace Z]
  experiment : RegularExperiment U Z
  read : Z → Y
  measurable : Measurable read
  law : ∀ θ ∈ U, (experiment.law θ).map read = ν θ
  bound : ∀ θ ∈ U, operatorMatrix p (fisherInformation (experiment.score θ)) ≤
    b • (1 : Matrix (Fin p) (Fin p) ℝ)

attribute [instance] Lift.meas

def radius (p : ℕ) (s B : ℝ) := √(B / p ^ s / p)

theorem radius_pos {p : ℕ} {B : ℝ} (hp : 0 < p) (s : ℝ) (hB : 0 < B) :
    0 < radius p s B := by unfold radius; positivity

theorem radius_sq {p : ℕ} {B : ℝ} (hp : 0 < p) (s : ℝ) (hB : 0 < B) :
    (p : ℝ) * (radius p s B)^2 = B / p ^ s := by
  rw [radius, Real.sq_sqrt (by positivity), mul_div_cancel₀ _ (by positivity)]

def constant (K c C : ℝ) := Real.pi^2 * K + factor C * c

theorem constant_pos {K c : ℝ} (hK : 0 < K) (hc : 0 ≤ c) (C : ℝ) :
    0 < constant K c C := by
  have hf := factor_pos C
  unfold constant
  positivity

theorem compare {p : ℕ} {s t v K c C w : ℝ} (hp : 0 < p) (ht : 0 < t)
    (hv : 0 < v) (hK : 0 < K) (hc : 0 ≤ c) (hw : 0 ≤ w) :
    ((p : ℝ)^s / t + w / v)⁻¹ / constant K c C ≤
    p / (information (radius p s (t / K)) + p * (factor C * c / v * w)) := by
  have hf := factor_pos C
  have hpr : 0 < (p : ℝ) := by exact_mod_cast hp
  have hm := constant_pos hK hc C
  have he : information (radius p s (t / K)) = p * (Real.pi^2 * K * ((p : ℝ)^s / t)) := by
    unfold information radius
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  rw [he, ← mul_add, div_mul_cancel_left₀ hpr.ne', ← one_div, ← one_div, div_div]
  apply one_div_le_one_div_of_le (by positivity)
  unfold constant
  nlinarith [mul_nonneg (show 0 ≤ Real.pi^2 * K by positivity) (show 0 ≤ w / v by positivity),
    mul_nonneg (show 0 ≤ factor C * c by positivity) (show 0 ≤ (p : ℝ)^s / t by positivity),
    show factor C * c / v * w = factor C * c * (w / v) by ring]

variable {p : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {n : ι → ℕ} {ρ : ι → ℝ}
variable {Y : ι → Type*} [∀ i, MeasurableSpace (Y i)] {X Θ : Type*} [MeasurableSpace X]
    {μ : Measure X}

scoped instance l2Measurable (μ : Measure X) : MeasurableSpace (Lp ℝ 2 μ) := borel _
scoped instance l2Borel (μ : Measure X) : BorelSpace (Lp ℝ 2 μ) := ⟨rfl⟩

def risk (n : ι → ℕ) (ρ : ι → ℝ) (S : Set Θ) (ν : Θ → (i : ι) → Measure (Y i))
    (target : Θ → RegressionFunction μ) :=
  federatedMinimaxRisk (X := Y) n ρ S (fun ξ i => iidLaw (ν ξ i) (n i))
    (fun ξ => (target ξ).toLp)

variable {S : Set Θ} {ν : Θ → (i : ι) → Measure (Y i)}
    {target : Θ → RegressionFunction μ} {s t v K c C : ℝ}

/-- The whole private record is obtained by a parameter-independent
measurable readout of the lifted experiment. -/
theorem submodel {U : Set (E p)} (n : ι → ℕ) (hρ : ∀ i, 0 ≤ ρ i)
    (V : OrthonormalFeatures μ p) (e : E p → Θ) (he : Set.MapsTo e U S)
    (htarget : ∀ θ ∈ U, target (e θ) = V.regression θ)
    {b : ι → ℝ} (L : ∀ i, Lift U (fun θ => ν (e θ) i) (b i)) :
    let F : FederatedSample U (fun i => (L i).Z) n := fun i _ => (L i).experiment
    federatedMinimaxRisk n ρ U F.law id ≤ risk n ρ S ν target := by
  intro F
  refine le_trans (federatedMinimaxRisk_preprocess_iid (fun i => (L i).read)
    (fun i => (L i).measurable) hρ (ψ := id) (U := U) n
    (μ := fun θ i => (L i).experiment.law θ) (ν := fun θ i => ν (e θ) i)
    (fun θ hθ i => (L i).law θ hθ)) ?_
  unfold risk
  apply federatedMinimaxRisk_submodel V.synthesis.adjoint V.synthesis.adjoint.continuous.measurable
  intro θ hθ
  refine ⟨e θ, he hθ, rfl, fun g => ?_⟩
  rw [htarget θ hθ]
  exact V.loss θ g

/-- Independent observations may have different laws within a site.
The common bound is imposed on their individual information matrices. -/
theorem sample_bound (n : ι → ℕ) (hp : 0 < p) (ht : 0 < t) (hv : 0 < v) (hK : 0 < K)
    (hc : 0 ≤ c) (hρ : ∀ i, 0 ≤ ρ i) (hC : ∀ i, ρ i ≤ C)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (F : FederatedSample (cube p (radius p s (t / K))) Y n)
    (hF : ∀ θ ∈ cube p (radius p s (t / K)), ∀ i j,
      operatorMatrix p (fisherInformation ((F i j).score θ)) ≤
        (c / v * w i) • (1 : Matrix (Fin p) (Fin p) ℝ)) :
    ENNReal.ofReal (((p : ℝ)^s / t + (∑ i, w i * precision p (n i) (ρ i)) / v)⁻¹ /
      constant K c C) ≤ federatedMinimaxRisk n ρ (cube p (radius p s (t / K))) F.law id := by
  have ha := radius_pos hp s (div_pos ht hK)
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hw' : 0 ≤ ∑ i, w i * precision p (n i) (ρ i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (precision_nonneg hp'
      (Nat.cast_nonneg _) (hρ i))
  refine (ENNReal.ofReal_le_ofReal (compare (s := s) (C := C) hp ht hv hK hc hw')).trans ?_
  have hf := factor_pos C
  apply F.trace_minimax ha hρ hp (Set.Subset.refl _)
    (fun i => (n i : ℝ) * (c / v * w i)) (fun i => by have := hw i; positivity) _ (by positivity)
  · rw [← mul_assoc, ← mul_assoc, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hi := client_bound hp' (Nat.cast_nonneg (n i)) (hρ i) (hC i)
    convert! mul_le_mul_of_nonneg_left hi (show 0 ≤ c / v * w i by have := hw i; positivity)
      using 1 <;> ring
  · intro θ hθ i
    rw [← Matrix.le_iff, F.info_eq_sum, mul_smul, Nat.cast_smul_eq_nsmul]
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using
      Finset.sum_le_sum (s := Finset.univ) fun j : Fin (n i) => fun _ => hF θ hθ i j

/-- A resolution-specific lower bound, before optimizing in the dimension.
Here `t` is the signal scale squared and `v` the noise variance. -/
theorem lower (n : ι → ℕ) (hp : 0 < p) (ht : 0 < t) (hv : 0 < v) (hK : 0 < K)
    (hc : 0 ≤ c) (hρ : ∀ i, 0 ≤ ρ i) (hC : ∀ i, ρ i ≤ C)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (V : OrthonormalFeatures μ p) (e : E p → Θ)
    (he : ∀ θ : E p, ‖θ‖^2 ≤ t / K / p^s → e θ ∈ S)
    (htarget : ∀ θ, target (e θ) = V.regression θ)
    (L : ∀ i, Lift (cube p (radius p s (t / K))) (fun θ => ν (e θ) i) (c / v * w i)) :
    ENNReal.ofReal (((p : ℝ)^s / t + (∑ i, w i * precision p (n i) (ρ i)) / v)⁻¹ /
      constant K c C) ≤ risk n ρ S ν target := by
  let a := radius p s (t / K)
  have hsub : Set.MapsTo e (cube p a) S := by
    intro θ hθ
    apply he
    exact (norm_sq_le p a hθ).trans_eq (radius_sq hp s (div_pos ht hK))
  let F : FederatedSample (cube p a) (fun i => (L i).Z) n := fun i _ => (L i).experiment
  refine le_trans ?_ (submodel n hρ V e hsub (fun θ _ => htarget θ) L)
  exact sample_bound n hp ht hv hK hc hρ hC w hw F (fun θ hθ i _ => (L i).bound θ hθ)

end Resolution
end FormalDP
end
