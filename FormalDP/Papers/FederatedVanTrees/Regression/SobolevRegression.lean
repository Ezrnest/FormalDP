import FormalDP.Statistics.Models.SobolevFrequency
import FormalDP.Statistics.Models.SobolevVector
import FormalDP.Papers.FederatedVanTrees.Regression.Balance

/-!
# Proposition IV.8 — nonparametric regression

Each record contains the original location and its noisy response. The
independent designs need only a common density bound, even within a client.
The multiplier is uniform in radius, noise variance, sizes and budgets.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
open CosinePrior FedRate Resolution TrigonometricSystem

namespace SobolevRegression

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℕ} {σ c : ℝ} (hσ : 0 < σ) {P : Measure X} [IsProbabilityMeasure P]
    (hc : 0 ≤ c) (hP : P ≤ ENNReal.ofReal c • μ)

/-- The measure comparison used below follows from the a.e. density bound. -/
theorem density_bound {g : X → ℝ≥0∞} (h : ∀ᵐ x ∂μ, g x ≤ ENNReal.ofReal c) :
    μ.withDensity g ≤ ENNReal.ofReal c • μ := by
  rw [← withDensity_const]
  exact withDensity_mono h

def lift (V : OrthonormalFeatures μ p) (U : Set (E p)) :
    Lift U (fun θ => FeatureRegression.law P σ (V.regression θ).eval) (c / σ^2 * 1) where
  Z := X × E 1
  experiment := FeatureRegression.experiment hσ P V.v V.measurable (V.design_memLp hP) U
  read := id
  measurable := measurable_id
  law θ _ := Measure.map_id
  bound θ _ := by
    rw [FeatureRegression.fisher, mul_one, div_eq_mul_inv, mul_comm c, ← inv_pow, mul_smul]
    exact smul_le_smul_of_nonneg_left (V.design_bound hP hc) (sq_nonneg _)

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {ρ : ι → ℝ} {C R α : ℝ}

def minimax (n : ι → ℕ) (ρ : ι → ℝ) (P : ι → Measure X) (σ : ℝ)
    (S : Set (RegressionFunction μ)) :=
  risk (Y := fun _ => X × E 1) n ρ S (fun f i => FeatureRegression.law (P i) σ f.eval) id

/-- Individual design laws may depend on both client and record. The
private data retain the original locations and the scalar responses. -/
def recordMinimax (n : ι → ℕ) (ρ : ι → ℝ) (P : (i : ι) → Fin (n i) → Measure X)
    (σ : ℝ) (S : Set (RegressionFunction μ)) :=
  federatedMinimaxRisk (X := fun _ => X × E 1) n ρ S
    (fun f i => Measure.pi (fun j => FeatureRegression.law (P i j) σ f.eval))
    (fun f => f.toLp)

theorem recordMinimax_iid (n : ι → ℕ) (ρ : ι → ℝ) (P : ι → Measure X) (σ : ℝ)
    (S : Set (RegressionFunction μ)) :
    recordMinimax n ρ (fun i _ => P i) σ S = minimax n ρ P σ S := rfl

section
variable {n : ι → ℕ} (W : OrthonormalFeatures μ p)
    (D : (i : ι) → Fin (n i) → Measure X) [∀ i j, IsProbabilityMeasure (D i j)]
    (hm : ∀ i j, MemLp W.v 2 (D i j))

def recordSample (U : Set (E p)) : FederatedSample U (fun _ => X × E 1) n :=
  fun i j => FeatureRegression.experiment hσ (D i j) W.v W.measurable (hm i j) U

omit [Fintype ι] [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem recordSample_law (U : Set (E p)) (θ : E p) (i : ι) :
    (recordSample hσ W D hm U).law θ i =
      Measure.pi (fun j => FeatureRegression.law (D i j) σ (W.regression θ).eval) := rfl

omit [Fintype ι] [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem recordSample_info (U : Set (E p)) (θ : E p) (i : ι) :
    (recordSample hσ W D hm U).info θ i =
      ∑ j, σ⁻¹^2 • designMoment ((D i j).map W.v) := by
  simp only [FederatedSample.info_eq_sum,recordSample,FeatureRegression.fisher]

end

theorem record_of_blocks {s K : ℝ} {S : Set (RegressionFunction μ)}
    (hS : HasSpectralBlocks S s (R^2 / K)) (hK : 0 < K) (hR : 0 < R)
    (hσ : 0 < σ) (hc : 0 ≤ c) {n : ι → ℕ} {D : (i : ι) → Fin (n i) → Measure X}
    [∀ i j, IsProbabilityMeasure (D i j)] (hD : ∀ i j, D i j ≤ ENNReal.ofReal c • μ)
    (hρ : ∀ i, 0 ≤ ρ i) (hC : ∀ i, ρ i ≤ C) (hp : 0 < p) :
    ENNReal.ofReal (((p : ℝ)^s / R^2 + (∑ i, precision p (n i) (ρ i)) / σ^2)⁻¹ /
      Resolution.constant K c C) ≤ recordMinimax n ρ D σ S := by
  obtain ⟨V,hV⟩ := hS p hp
  let a := radius p s (R^2 / K)
  let F := recordSample hσ V D (fun i j => V.design_memLp (hD i j)) (cube p a)
  have h := Resolution.sample_bound (s := s) n hp (sq_pos_of_pos hR) (sq_pos_of_pos hσ)
    hK hc hρ hC (fun _ => 1) (fun _ => zero_le_one) F
    (fun θ hθ i j => (lift hσ hc (hD i j) V _).bound θ hθ)
  simp only [one_mul] at h
  refine h.trans ?_
  unfold recordMinimax
  apply federatedMinimaxRisk_submodel V.synthesis.adjoint V.synthesis.adjoint.continuous.measurable
  intro θ hθ
  refine ⟨V.regression θ,hV θ ?_,rfl,V.loss θ⟩
  exact (norm_sq_le p a hθ).trans_eq (radius_sq hp s (div_pos (sq_pos_of_pos hR) hK))

theorem of_blocks {s K : ℝ} {S : Set (RegressionFunction μ)}
    (hS : HasSpectralBlocks S s (R^2 / K)) (hK : 0 < K) (hR : 0 < R)
    (hσ : 0 < σ) (hc : 0 ≤ c) {P : ι → Measure X} [∀ i, IsProbabilityMeasure (P i)]
    (hP : ∀ i, P i ≤ ENNReal.ofReal c • μ) (n : ι → ℕ)
    (hρ : ∀ i, 0 ≤ ρ i) (hC : ∀ i, ρ i ≤ C) (hp : 0 < p) :
    ENNReal.ofReal (((p : ℝ)^s / R^2 + (∑ i, precision p (n i) (ρ i)) / σ^2)⁻¹ /
      Resolution.constant K c C) ≤ minimax n ρ P σ S := by
  exact record_of_blocks hS hK hR hσ hc (D := fun i (_ : Fin (n i)) => P i)
    (fun i _ => hP i) hρ hC hp

variable {d q : ℕ} (hd : 0 < d) (hq : 0 < q) (hα : 0 < α) (hR : 0 < R)
    {Q : ι → Measure (Box d)} [∀ i, IsProbabilityMeasure (Q i)]
    (hQ : ∀ i, Q i ≤ ENNReal.ofReal c • uniform d)

variable {S : Set (RegressionFunction μ)} {A : ℝ}
    (hS : HasSpectralBlocks S (2 * α / d) (R^2 / A)) (hA : 0 < A)
    {Q₀ : ι → Measure X} [∀ i, IsProbabilityMeasure (Q₀ i)]
    (hD : ∀ i, Q₀ i ≤ ENNReal.ofReal c • μ)

include hS hA hR hσ hc hD in
/-- The general rate for any class with orthonormal coefficient balls. -/
theorem general_of_blocks (n : ι → ℕ) (hρ : ∀ i, 0 ≤ ρ i) (hC : ∀ i, ρ i ≤ C) :
    (⨆ p : ℕ, ⨆ _ : 0 < p, ENNReal.ofReal
      (((p : ℝ)^(2 * α / d) / R^2 + (∑ i, precision p (n i) (ρ i)) / σ^2)⁻¹ /
        Resolution.constant A c C)) ≤
      minimax n ρ Q₀ σ S :=
  iSup₂_le fun _ hp => of_blocks hS hA hR hσ hc hD n hρ hC hp

include hd hq hα hR hσ hc hQ in
/-- `prop:app-nonparametric-regression`, general rate. -/
theorem general (n : ι → ℕ) (hρ : ∀ i, 0 ≤ ρ i) (hC : ∀ i, ρ i ≤ C) :
    (⨆ p : ℕ, ⨆ _ : 0 < p, ENNReal.ofReal
      (((p : ℝ)^(2 * α / d) / R^2 + (∑ i, precision p (n i) (ρ i)) / σ^2)⁻¹ /
        Resolution.constant (Sobolev.constant d α) c C)) ≤
      minimax n ρ Q σ (Sobolev.ball d q α R) :=
  general_of_blocks hσ hc hR (Sobolev.blocks hd hq hα.le R) (Sobolev.constant_pos d α) hQ n hρ hC

include hd hα hR in
theorem sampling_term (M : ℝ) :
    term (2 * α / d) 1 (R^2) (σ^2) M =
      (ENNReal.ofReal R) ^ (2 * (d : ℝ) / (2 * α + d)) *
      (ENNReal.ofReal (σ^2) / ENNReal.ofReal M) ^ (2 * α / (2 * α + d)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [term, ENNReal.ofReal_pow hR.le, ← ENNReal.rpow_natCast_mul]
  push_cast
  congr 2 <;> field_simp

include hd hα hR in
theorem privacy_term (M : ℝ) :
    term (2 * α / d) 2 (R^2) (σ^2) M =
      (ENNReal.ofReal R) ^ (2 * (d : ℝ) / (α + d)) *
      (ENNReal.ofReal (σ^2) / ENNReal.ofReal M) ^ (α / (α + d)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [term, ENNReal.ofReal_pow hR.le, ← ENNReal.rpow_natCast_mul]
  push_cast
  congr 2 <;> field_simp

include hd hα hA hR hσ hc in
private theorem homogeneous_balance (m N : ℕ) {ε : ℝ} (hε : 0 ≤ ε) {riskValue : ℝ≥0∞}
    (h : ∀ p : ℕ, 0 < p → ENNReal.ofReal
      (((p : ℝ)^(2 * α / d) / R^2 + (m * precision p N ε) / σ^2)⁻¹ /
        Resolution.constant A c C) ≤ riskValue) :
    let m : ℝ := m
    min (ENNReal.ofReal (R^2))
      ((ENNReal.ofReal R) ^ (2 * (d : ℝ) / (2 * α + d)) *
        (ENNReal.ofReal (σ^2) / ENNReal.ofReal (m * N)) ^ (2 * α / (2 * α + d)) +
       (ENNReal.ofReal R) ^ (2 * (d : ℝ) / (α + d)) *
        (ENNReal.ofReal (σ^2) / ENNReal.ofReal (ε * m * (N : ℝ)^2)) ^ (α / (α + d))) ≤
      ENNReal.ofReal (2 * (rounding (2 * α / d) * Resolution.constant A c C)) *
      riskValue := by
  intro m'
  let s := 2 * α / d
  let K := Resolution.constant A c C
  have hK : 0 < K := Resolution.constant_pos hA hc C
  have hs : 0 < s := by unfold s; positivity
  have hr := rounding_pos s
  have hm : 0 ≤ m' := Nat.cast_nonneg _
  let D := fun p : ℕ => m' * precision p N ε
  have hnonneg (p : ℕ) (hp : 0 < p) : 0 ≤ D p := mul_nonneg hm
    (precision_nonneg (by positivity) (Nat.cast_nonneg _) hε)
  have he (p : ℕ) (hp : 0 < p) :
      ENNReal.ofReal (((p : ℝ)^s / R^2 + D p / σ^2)⁻¹ / K) ≤
        riskValue := h p hp
  rw [← sampling_term hd hα hR, ← privacy_term hd hα hR, two_mul (rounding _ * _)]
  have h₁ (p : ℕ) (_ : 0 < p) : D p ≤ m' * N / (p : ℝ) ^ (1 : ℝ) := by
    rw [Real.rpow_one, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) hm
  have h₂ (p : ℕ) (_ : 0 < p) : D p ≤ ε * m' * (N : ℝ)^2 / (p : ℝ) ^ (2 : ℝ) := by
    rw [Real.rpow_two, mul_comm ε, mul_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) hm
  exact combine (mul_pos hr hK).le (mul_pos hr hK).le
    (balance hs zero_le_one (sq_pos_of_pos hR) (sq_pos_of_pos hσ) (by positivity) hK hnonneg h₁ he)
    (balance hs (by norm_num) (sq_pos_of_pos hR) (sq_pos_of_pos hσ) (by positivity) hK hnonneg h₂ he)

include hS hA hR hσ hc in
/-- IV.8 with independent, record-specific locations under the same density bound. -/
theorem general_records {n : ι → ℕ} {D : (i : ι) → Fin (n i) → Measure X}
    [∀ i j, IsProbabilityMeasure (D i j)] (hD : ∀ i j, D i j ≤ ENNReal.ofReal c • μ)
    (hρ : ∀ i, 0 ≤ ρ i) (hC : ∀ i, ρ i ≤ C) :
    (⨆ p : ℕ, ⨆ _ : 0 < p, ENNReal.ofReal
      (((p : ℝ)^(2 * α / d) / R^2 + (∑ i, precision p (n i) (ρ i)) / σ^2)⁻¹ /
        Resolution.constant A c C)) ≤ recordMinimax n ρ D σ S :=
  iSup₂_le fun _ hp => record_of_blocks hS hA hR hσ hc hD hρ hC hp

include hd hα hS hA hR hσ hc in
/-- Homogeneity of sizes and budgets does not require identical design laws. -/
theorem homogeneous_records {N : ℕ} {D : ι → Fin N → Measure X}
    [∀ i j, IsProbabilityMeasure (D i j)] (hD : ∀ i j, D i j ≤ ENNReal.ofReal c • μ)
    {ε : ℝ} (hε : 0 ≤ ε) (hC : ε ≤ C) :
    let m : ℝ := Fintype.card ι
    min (ENNReal.ofReal (R^2))
      ((ENNReal.ofReal R) ^ (2 * (d : ℝ) / (2 * α + d)) *
        (ENNReal.ofReal (σ^2) / ENNReal.ofReal (m * N)) ^ (2 * α / (2 * α + d)) +
       (ENNReal.ofReal R) ^ (2 * (d : ℝ) / (α + d)) *
        (ENNReal.ofReal (σ^2) / ENNReal.ofReal (ε * m * (N : ℝ)^2)) ^ (α / (α + d))) ≤
      ENNReal.ofReal (2 * (rounding (2 * α / d) * Resolution.constant A c C)) *
      recordMinimax (fun _ => N) (fun _ => ε) D σ S := by
  apply homogeneous_balance hσ hc hd hα hR hA (Fintype.card ι) N hε
  intro p hp
  simpa using record_of_blocks hS hA hR hσ hc (n := fun _ => N) (D := D) hD
    (ρ := fun _ => ε) (fun _ => hε) (fun _ => hC) hp

include hd hα hS hA hR hσ hc in
/-- An upper bound for the rounding constant involving only the smoothness.
This version is uniform in the dimension whenever the block constant is. -/
theorem homogeneous_uniform {N : ℕ} {D : ι → Fin N → Measure X}
    [∀ i j, IsProbabilityMeasure (D i j)] (hD : ∀ i j, D i j ≤ ENNReal.ofReal c • μ)
    {ε : ℝ} (hε : 0 ≤ ε) (hC : ε ≤ C) :
    let m : ℝ := Fintype.card ι
    min (ENNReal.ofReal (R^2))
      ((ENNReal.ofReal R) ^ (2 * (d : ℝ) / (2 * α + d)) *
        (ENNReal.ofReal (σ^2) / ENNReal.ofReal (m * N)) ^ (2 * α / (2 * α + d)) +
       (ENNReal.ofReal R) ^ (2 * (d : ℝ) / (α + d)) *
        (ENNReal.ofReal (σ^2) / ENNReal.ofReal (ε * m * (N : ℝ)^2)) ^ (α / (α + d))) ≤
      ENNReal.ofReal (2 * (rounding (2 * α) * Resolution.constant A c C)) *
      recordMinimax (fun _ => N) (fun _ => ε) D σ S := by
  have hr : rounding (2 * α / d) ≤ rounding (2 * α) := by
    unfold rounding
    exact add_le_add_left (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (div_le_self (by positivity) (by exact_mod_cast hd))) _
  have hk := Resolution.constant_pos hA hc C
  refine (homogeneous_records hσ hc hd hα hR hS hA hD hε hC).trans ?_
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hr hk.le) (by norm_num))) _

include hd hα hS hA hR hσ hc hD in
/-- The homogeneous rate for any class with orthonormal coefficient balls. -/
theorem homogeneous_of_blocks (N : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (hC : ε ≤ C) :
    let m : ℝ := Fintype.card ι
    min (ENNReal.ofReal (R^2))
      ((ENNReal.ofReal R) ^ (2 * (d : ℝ) / (2 * α + d)) *
        (ENNReal.ofReal (σ^2) / ENNReal.ofReal (m * N)) ^ (2 * α / (2 * α + d)) +
       (ENNReal.ofReal R) ^ (2 * (d : ℝ) / (α + d)) *
        (ENNReal.ofReal (σ^2) / ENNReal.ofReal (ε * m * (N : ℝ)^2)) ^ (α / (α + d))) ≤
      ENNReal.ofReal (2 * (rounding (2 * α / d) * Resolution.constant A c C)) *
      minimax (fun _ => N) (fun _ => ε) Q₀ σ S := by
  exact homogeneous_records hσ hc hd hα hR hS hA
    (D := fun i (_ : Fin N) => Q₀ i) (fun i _ => hD i) hε hC

include hd hq hα hR hσ hc hQ in
/-- `prop:app-nonparametric-regression`, homogeneous rate. -/
theorem homogeneous (N : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (hC : ε ≤ C) :
    let m : ℝ := Fintype.card ι
    min (ENNReal.ofReal (R^2))
      ((ENNReal.ofReal R) ^ (2 * (d : ℝ) / (2 * α + d)) *
        (ENNReal.ofReal (σ^2) / ENNReal.ofReal (m * N)) ^ (2 * α / (2 * α + d)) +
       (ENNReal.ofReal R) ^ (2 * (d : ℝ) / (α + d)) *
        (ENNReal.ofReal (σ^2) / ENNReal.ofReal (ε * m * (N : ℝ)^2)) ^ (α / (α + d))) ≤
      ENNReal.ofReal (2 * (rounding (2 * α / d) * Resolution.constant (Sobolev.constant d α) c C)) *
      minimax (fun _ => N) (fun _ => ε) Q σ (Sobolev.ball d q α R) :=
  homogeneous_of_blocks hσ hc hd hα hR (Sobolev.blocks hd hq hα.le R)
    (Sobolev.constant_pos d α) hQ N hε hC

include hd hq hR hσ hc in
/-- IV.8 with the maximum-frequency Sobolev norm. The constant depends only
on the smoothness, the bound on design densities and the budget ceiling. -/
theorem maxFrequency_general (hα : 0 ≤ α) {n : ι → ℕ}
    {D : (i : ι) → Fin (n i) → Measure (Box d)}
    [∀ i j, IsProbabilityMeasure (D i j)] (hD : ∀ i j, D i j ≤ ENNReal.ofReal c • uniform d)
    (hρ : ∀ i, 0 ≤ ρ i) (hC : ∀ i, ρ i ≤ C) :
    (⨆ p : ℕ, ⨆ _ : 0 < p, ENNReal.ofReal
      (((p : ℝ)^(2 * α / d) / R^2 + (∑ i, precision p (n i) (ρ i)) / σ^2)⁻¹ /
        Resolution.constant ((5 : ℝ)^α) c C)) ≤
      recordMinimax n ρ D σ (Sobolev.maxFrequencyBall d q α R) :=
  general_records hσ hc hR (Sobolev.maxFrequency_blocks hd hq hα R)
    (by positivity) hD hρ hC

include hd hq hα hR hσ hc in
/-- Both the resolution and its integer rounding can be controlled
uniformly in the dimension, including when the common budget is zero. -/
theorem maxFrequency_homogeneous {N : ℕ} {D : ι → Fin N → Measure (Box d)}
    [∀ i j, IsProbabilityMeasure (D i j)] (hD : ∀ i j, D i j ≤ ENNReal.ofReal c • uniform d)
    {ε : ℝ} (hε : 0 ≤ ε) (hC : ε ≤ C) :
    let m : ℝ := Fintype.card ι
    min (ENNReal.ofReal (R^2))
      ((ENNReal.ofReal R) ^ (2 * (d : ℝ) / (2 * α + d)) *
        (ENNReal.ofReal (σ^2) / ENNReal.ofReal (m * N)) ^ (2 * α / (2 * α + d)) +
       (ENNReal.ofReal R) ^ (2 * (d : ℝ) / (α + d)) *
        (ENNReal.ofReal (σ^2) / ENNReal.ofReal (ε * m * (N : ℝ)^2)) ^ (α / (α + d))) ≤
      ENNReal.ofReal (2 * (rounding (2 * α) * Resolution.constant ((5 : ℝ)^α) c C)) *
      recordMinimax (fun _ => N) (fun _ => ε) D σ (Sobolev.maxFrequencyBall d q α R) :=
  homogeneous_uniform hσ hc hd hα hR (Sobolev.maxFrequency_blocks hd hq hα.le R)
    (by positivity) hD hε hC

include hd hα hR hσ hc in
/-- `prop:app-nonparametric-regression` on a cube with all in-domain
directions of differencing. The constant is uniform over dimensions. -/
theorem vector_general {n : ι → ℕ}
    {D : (i : ι) → Fin (n i) → Measure (Box d)}
    [∀ i j, IsProbabilityMeasure (D i j)] (hD : ∀ i j, D i j ≤ ENNReal.ofReal c • uniform d)
    (hρ : ∀ i, 0 ≤ ρ i) (hC : ∀ i, ρ i ≤ C) :
    (⨆ p : ℕ, ⨆ _ : 0 < p, ENNReal.ofReal
      (((p : ℝ)^(2 * α / d) / R^2 + (∑ i, precision p (n i) (ρ i)) / σ^2)⁻¹ /
        Resolution.constant (Sobolev.vectorBound α) c C)) ≤
      recordMinimax n ρ D σ (Sobolev.vectorBall d α R) :=
  general_records hσ hc hR (Sobolev.vector_blocks hd hα R)
    (Sobolev.vectorBound_pos hα) hD hρ hC

include hd hα hR hσ hc in
/-- The homogeneous IV.8 rate for the same ball, including a zero common
privacy budget or no samples. The radius is unchanged in every dimension. -/
theorem vector_homogeneous {N : ℕ} {D : ι → Fin N → Measure (Box d)}
    [∀ i j, IsProbabilityMeasure (D i j)] (hD : ∀ i j, D i j ≤ ENNReal.ofReal c • uniform d)
    {ε : ℝ} (hε : 0 ≤ ε) (hC : ε ≤ C) :
    let m : ℝ := Fintype.card ι
    min (ENNReal.ofReal (R^2))
      ((ENNReal.ofReal R) ^ (2 * (d : ℝ) / (2 * α + d)) *
        (ENNReal.ofReal (σ^2) / ENNReal.ofReal (m * N)) ^ (2 * α / (2 * α + d)) +
       (ENNReal.ofReal R) ^ (2 * (d : ℝ) / (α + d)) *
        (ENNReal.ofReal (σ^2) / ENNReal.ofReal (ε * m * (N : ℝ)^2)) ^ (α / (α + d))) ≤
      ENNReal.ofReal (2 * (rounding (2 * α) * Resolution.constant (Sobolev.vectorBound α) c C)) *
      recordMinimax (fun _ => N) (fun _ => ε) D σ (Sobolev.vectorBall d α R) :=
  homogeneous_uniform hσ hc hd hα hR (Sobolev.vector_blocks hd hα R)
    (Sobolev.vectorBound_pos hα) hD hε hC

end SobolevRegression
end FormalDP
end
