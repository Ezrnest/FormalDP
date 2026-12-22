import FormalDP.Papers.FederatedVanTrees.Comparisons.GraphResistance

/-!
# Bradley–Terry risk under full interaction

The information prior is placed in whitened coordinates and the readout
target remains the actual centered vector. No condition number bound
is needed for the regularized lower bound.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
open Directional CenteredCoordinates
namespace ComparisonGraph
variable {p : ℕ} {ι : Type*} [Fintype ι]
local notation "Full" => Matrix (Fin (p+1)) (Fin (p+1)) ℝ
local notation "Small" => Matrix (Fin p) (Fin p) ℝ
open CosinePrior FedRate BinaryExperiment

def weights (n : ι → ℕ) (ρ : ι → ℝ) (i : ι) := weight 1 (n i) (ρ i)

omit [Fintype ι] in
theorem weights_nonneg (n : ι → ℕ) (ρ : ι → ℝ) (i : ι) : 0 ≤ weights n ρ i :=
  weight_nonneg zero_le_one _ _

variable (e : ι → Edge p) (n : ι → ℕ) {ρ : ι → ℝ} {C B B₀ : ℝ} (hρ : ∀ i, 0 ≤ ρ i)
local notation "w" => weights n ρ

def law (θ : E (p+1)) (i : ι) : Measure Bool := bernoulliMeasure true false (win (contrast (e i)) θ)

instance (θ : E (p+1)) (i : ι) : IsProbabilityMeasure (law e θ i) := by unfold law; infer_instance

omit [Fintype ι] in
theorem win_rate (θ : E (p+1)) (i : ι) :
    (law e θ i).real {true} = logisticMean (θ (e i).1 - θ (e i).2) := by
  rw [← contrast_inner]
  change (bernoulliMeasure true false (win (contrast (e i)) θ)).real {true} =
    (win (contrast (e i)) θ : ℝ)
  rw [bernoulliMeasure_real_apply _ (measurableSet_singleton _)]
  simp

def records (θ : E (p+1)) (i : ι) := iidLaw (law e θ i) (n i)

def experiment (ρ : ι → ℝ) (U : Set (E p)) : FederatedSample U (fun _ => Bool) n :=
  fun i _ => logistic (vector e (weights n ρ) (e i)) U

theorem experiment_law (U : Set (E p)) (x : E p) :
    (experiment e n ρ U).law x = records e n (chart e w x) := by
  funext i
  have he : win (vector e w (e i)) x = win (contrast (e i)) (chart e w x) := by
    apply Subtype.ext
    simp only [win, vector_inner, contrast_inner]
  change iidLaw (bernoulliMeasure true false (win (vector e w (e i)) x)) (n i) = _
  rw [he]
  rfl

theorem info (U : Set (E p)) (x : E p) (i : ι) :
    (((1/4 : ℝ) * n i) • directionMatrix (vector e w (e i)) -
      (experiment e n ρ U).info x i).PosSemidef := by
  rw [FederatedSample.info_eq_sum]
  simp only [experiment, logistic_fisher, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, ← sub_smul]
  apply (directionMatrix_posSemidef _).smul
  rw [mul_comm (1/4 : ℝ)]
  apply sub_nonneg.mpr
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  nlinarith [sq_nonneg (logisticMean ⟪vector e w (e i),x⟫ - 1/2)]

variable [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

def risk (ρ : ι → ℝ) (B : ℝ) :=
  federatedMinimaxRisk (X := fun _ => Bool) n ρ (region e B) (records e n) id

include hρ in
/-- IV.7, `eq:app-bradley-terry-regularized-lower`, with explicit
constants and possibly different sample sizes across clients. -/
theorem regularized_lower (hp : 0 < p) (hB : 0 < B) (hC : ∀ i, ρ i ≤ C)
    (hg : connected e w) :
    ENNReal.ofReal ((pseudoinverse e w (weights_nonneg n ρ)).trace /
      (Real.pi^2 * (p * maxResistance e w (weights_nonneg n ρ) / B^2) + factor C / 2)) ≤
      risk e n ρ B := by
  let hw := weights_nonneg n ρ
  let a := width e w hw B
  let R := chart e w
  let F := experiment e n ρ (cube p a)
  have ha := width_pos e w hw hg hp hB
  have hcov := whitened e w hw hg
  have hh : (design (vector e w ∘ e) w).PosDef := by rw [hcov]; exact Matrix.PosDef.one
  have hπ : (information a • design (vector e w ∘ e) w -
      information a • (1 : Small)).PosSemidef := by
    rw [hcov, sub_self]
    exact Matrix.PosSemidef.zero
  have hl := Directional.lower F (vector e w ∘ e) ha zero_le_one
    (by norm_num : (0 : ℝ) ≤ 1/4) (information_pos ha) hρ hC (Set.Subset.refl _)
    R (fun x _ => info e n (ρ := ρ) _ x) hh hπ
  dsimp only at hl
  have hu : federatedMinimaxRisk n ρ (cube p a) F.law R ≤ risk e n ρ B := by
    apply federatedMinimaxRisk_mono
    intro x hx
    exact ⟨R x, chart_range e w hw hg hp hB hx, experiment_law e n (ρ := ρ) _ x, rfl⟩
  refine le_trans ?_ (hl.trans hu)
  erw [hcov, show (1 : Small)⁻¹ = 1 by simp, Matrix.mul_one, chart_covariance e w hw hg,
    width_information e w hw hg hp hB, show (1/4 : ℝ) * (factor C * (1+1)) = factor C/2 by ring]

end ComparisonGraph
end FormalDP
end
