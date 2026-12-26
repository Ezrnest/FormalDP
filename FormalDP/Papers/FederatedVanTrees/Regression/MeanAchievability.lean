import FormalDP.Statistics.Models.ClippedLocation
import FormalDP.Papers.FederatedVanTrees.Regression.WeightedMeans
import FormalDP.Papers.FederatedVanTrees.Regression.HomogeneousGaussian

/-!
# Achievability on the parameter cube of IV.1

Each client releases a private mean of bounded coordinate statistics.
The server uses the inverse of the *population* clipped moment, then
the exact radius cap when no improvement is possible. The constant
tracks the ratio of the cube radius to the known noise scale.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
open CosinePrior ClippedLocation FedRate
namespace FedGaussian
variable {p : ℕ} {a b σ : ℝ}

def noise (σ : ℝ) := gaussianReal 0 (NNReal.mk (σ^2) (sq_nonneg σ))

instance noise_probability (σ : ℝ) : IsProbabilityMeasure (noise σ) := by
  unfold noise
  infer_instance

theorem noise_bound (σ : ℝ) : MemLp id 2 (noise σ) ∧ (∫ z, z^2 ∂noise σ) ≤ σ^2 := by
  have hh : MeanVariance (noise σ) id 0 (σ^2) :=
    ⟨memLp_id_gaussianReal 2,by simp [noise],variance_fun_id_gaussianReal.le⟩
  exact ⟨hh.memLp, by simpa using hh.sq_error⟩

theorem clipped_moments (θ : E p) (j : Fin p) (hj : |θ j| ≤ b) (σ : ℝ) :
    MeanVariance (gaussianLocationLaw θ σ) (fun x => clip b (x j))
      (moment (noise σ) b (θ j)) (σ^2) := by
  obtain ⟨hz,hv⟩ := noise_bound σ
  have hs := (mean_variance hz hv hj).comp (measurePreserving_eval
    (fun _ : Fin p => noise σ) j)
  rw [gaussianLocationLaw_eq_coordinateGaussian,coordinateGaussian_eq_add_noise]
  apply MeanVariance.map _ (by fun_prop) (by fun_prop)
  unfold coordinateGaussian
  apply MeanVariance.map _ (euclideanCoordinateEquiv p).measurable (by fun_prop)
  exact hs

theorem clipped_diameter (p : ℕ) (hb : 0 ≤ b) :
    DiameterLE (coords (p := p) (clip b)) (2*b*Real.sqrt p) := by
  intro x y
  have hn (z : E p) : ‖coords (clip b) z‖ ≤ b*Real.sqrt p := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),mul_comm]
    exact norm_sq_le p b (fun j => clip_le hb _)
  exact (norm_sub_le _ _).trans (by linarith [hn x,hn y])

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {n : ι → ℕ} {ρ : ι → ℝ}

/-- One simultaneous vector per client, valid for heterogeneous
sample sizes and budgets, including zero and arbitrarily large budgets. -/
theorem mean_achieves (ha : 0 ≤ a) (hp : 0 < p) (hσ : 0 < σ)
    (n : ι → ℕ) (hρ : ∀ i, 0 ≤ ρ i) :
    OneRound.Achieves (X := fun _ => E p) (E p) n ρ (cube p a)
      (fun θ i => Measure.pi (fun _ : Fin (n i) => gaussianLocationLaw θ σ)) id
      (ENNReal.ofReal (capped (p*a^2) ((4/3)^2 * (σ^2 + 2*(a+2*σ)^2))
        (∑ i, precision p (n i) (ρ i)))) := by
  obtain ⟨hz,hv⟩ := noise_bound σ
  obtain ⟨T,hT,ht⟩ := readout hσ hz hv a p
  let b := a+2*σ
  have hb : 0 ≤ b := by unfold b; positivity
  have he : WeightedMeans.cost p (σ^2) (2*b*Real.sqrt p) = σ^2 + 2*b^2 := by
    rw [WeightedMeans.cost,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    field_simp
  rw [← he]
  exact WeightedMeans.achieves hp n hρ (cube p a) (fun θ _ => gaussianLocationLaw θ σ)
    id (fun _ hθ => norm_sq_le p a hθ) (fun _ => coords (clip b))
    (fun _ => measurable_coords (continuous_clip _).measurable) (by positivity)
    (fun _ => clipped_diameter _ hb) (coords (moment (noise σ) b)) (sq_nonneg _)
    (fun θ hθ _ j => clipped_moments θ j ((hθ j).trans (by unfold b; linarith)) σ)
    T hT (sq_nonneg _) ht

def meanFactor (a σ : ℝ) : ℝ := (4/3)^2 * (1 + 2*(a/σ + 2)^2)

theorem one_le_meanFactor (a σ : ℝ) : 1 ≤ meanFactor a σ := by
  unfold meanFactor
  linarith [sq_nonneg (a/σ + 2)]

/-- Same normalization as the heterogeneous IV.1 lower bound.
The multiplier is 304/9 for unit scale and radius. -/
theorem mean_upper (ha : 0 ≤ a) (hp : 0 < p) (hσ : 0 < σ)
    (n : ι → ℕ) (hρ : ∀ i, 0 ≤ ρ i) :
    federatedMinimaxRisk (X := fun _ => E p) n ρ (cube p a)
      (fun θ i => Measure.pi (fun _ : Fin (n i) => gaussianLocationLaw θ σ)) id ≤
      ENNReal.ofReal (meanFactor a σ * capped (p*a^2) (σ^2)
        (∑ i, precision p (n i) (ρ i))) := by
  refine le_trans (mean_achieves ha hp hσ n hρ).minimax_le (ENNReal.ofReal_le_ofReal ?_)
  have hf := one_le_meanFactor a σ
  have he : (4/3)^2 * (σ^2 + 2*(a+2*σ)^2) = meanFactor a σ * σ^2 := by
    unfold meanFactor
    field_simp
  have hh : (p : ℝ)*a^2 ≤ meanFactor a σ * (p*a^2) :=
    le_mul_of_one_le_left (by positivity) hf
  unfold capped
  split
  · exact hh
  · rw [mul_min_of_nonneg _ _ (zero_le_one.trans hf),he,mul_div_assoc]
    exact min_le_min hh le_rfl

/-- Two-sided risk bounds for the first row of the rate table.
The unit cube and the cap are retained, including zero information. -/
theorem mean_homogeneous_rate {N : ℕ} {β C : ℝ} (hn : ∀ i, n i = N)
    (hr : ∀ i, ρ i = β) (hβ : 0 ≤ β) (hC : β ≤ C) (hp : 0 < p) (hσ : 0 < σ) :
    let r := homogeneous p (σ^2) p (Fintype.card ι) N β
    let R := federatedMinimaxRisk (X := fun _ => E p) n ρ (cube p 1)
      (fun θ i => Measure.pi (fun _ : Fin (n i) => gaussianLocationLaw θ σ)) id
    ENNReal.ofReal (r / (2 * (Real.pi^2 + factor C))) ≤ R ∧
      R ≤ ENNReal.ofReal (meanFactor 1 σ * r) := by
  refine ⟨mean_homogeneous hn hr hβ hC hp hσ,?_⟩
  have hu := mean_upper (by norm_num : (0:ℝ) ≤ 1) hp hσ n
    (ρ := ρ) (fun i => (hr i).symm ▸ hβ)
  simp only [one_pow,mul_one,hn,hr,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hu
  exact le_trans hu (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (homogeneous_comparison hp (by positivity) (pow_pos hσ _) hβ).1
    (zero_le_one.trans (one_le_meanFactor 1 σ))))

end FedGaussian
end FormalDP
end
