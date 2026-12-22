import FormalDP.Papers.FederatedVanTrees.Comparisons.BradleyMessages

/-!
# Bradley–Terry minimax risk

The perturbed logistic minimizer is defined on a whitened copy of
the original score polytope. The bounds use the full weighted graph,
not the unweighted incidence graph.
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
open LogisticCriterion FedRate
variable [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (e : ι → Edge p) (n : ι → ℕ) {ρ : ι → ℝ} {C B B₀ κ c₀ : ℝ} (hρ : ∀ i, 0 ≤ ρ i)
local notation "w" => weights n ρ
local notation "hw" => weights_nonneg n ρ
local notation "v" => precisions n ρ
local notation "V" => (vector e v ∘ e)
local notation "T" => chart e v

include hρ in
/-- The noninteractive upper bound in terms of a positive lower bound
on the spectrum of the centered design. -/
theorem achieves_of_gap (hB : 0 < B) (h₀ : B ≤ B₀) (hg : connected e w)
    {l : ℝ} (hl : 0 < l) (hgap : (reduced e w - l • (1 : Small)).PosSemidef) :
    OneRound.Achieves (X := fun _ => Bool) (E 1) n ρ (region e B) (records e n) id
      (ENNReal.ofReal ((2*l)⁻¹ * (curvature B₀^2)⁻¹ * p)) := by
  have hv := precisions_nonneg n ρ
  have hv' := precisions_connected e n ρ hg
  have hd := whitened e v hv hv'
  obtain ⟨A,hm,ha⟩ := readout V v hv hd hB.le h₀
  let L := T ∘ A ∘ summary V v
  have hm' : Measurable L := (chart e v).continuous.measurable.comp
    (hm.comp (measurable_summary V v))
  apply OneRound.achieves _ (private_message n ρ hρ) L hm'
  intro θ hθ
  obtain ⟨t,rfl⟩ := chart_surjective e v ((connected_iff _ _ hv).mp hv') hθ.1
  have ht : t ∈ domain V B := by
    intro i
    rw [Function.comp_apply, vector_inner]
    exact hθ.2 i
  have hk := curvature_pos B₀
  have hc : 0 ≤ (2*l)⁻¹ * (curvature B₀^2)⁻¹ := by positivity
  rw [ENNReal.ofReal_mul hc]
  refine le_trans ?_ (mul_le_mul_right (summary_error e n ρ hg t) _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro z
  dsimp only [L, Function.comp_apply, id_eq]
  rw [← ENNReal.ofReal_mul hc, ← map_sub, mul_assoc]
  apply ENNReal.ofReal_le_ofReal
  exact (chart_error e v (by positivity : 0 < 2*l) (precision_gap e n ρ hgap) _).trans
    (mul_le_mul_of_nonneg_left ((ha _).2.2 t ht) (by positivity))

include hρ in
/-- A single scalar per client attains the upper side of IV.7. -/
theorem achieves (hp : 0 < p) (hB : 0 < B) (h₀ : B ≤ B₀)
    (hg : connected e w) (hk : 0 < κ) (hs : spectralCondition e w κ) :
    OneRound.Achieves (X := fun _ => Bool) (E 1) n ρ (region e B) (records e n) id
      (ENNReal.ofReal (κ / (2 * curvature B₀^2) * (pseudoinverse e w hw).trace)) := by
  obtain ⟨l,hl,hlo,hhi⟩ := spectral_bounds e w hw hg hp hs
  refine (achieves_of_gap e n hρ hB h₀ hg hl hlo).mono (ENNReal.ofReal_le_ofReal ?_)
  have hc := curvature_pos B₀
  calc
    _ = ((p : ℝ) / l) / (2 * curvature B₀^2) := by field_simp
    _ ≤ (κ * (pseudoinverse e w hw).trace) / (2 * curvature B₀^2) :=
      div_le_div_of_nonneg_right (trace_bound e w hw hg hl hk hhi) (by positivity)
    _ = _ := by ring

include hρ in
theorem upper_of_gap (hB : 0 < B) (h₀ : B ≤ B₀) (hg : connected e w)
    {l : ℝ} (hl : 0 < l) (hgap : (reduced e w - l • (1 : Small)).PosSemidef) :
    risk e n ρ B ≤ ENNReal.ofReal ((2*l)⁻¹ * (curvature B₀^2)⁻¹ * p) :=
  (achieves_of_gap e n hρ hB h₀ hg hl hgap).minimax_le

include hρ in
theorem upper (hp : 0 < p) (hB : 0 < B) (h₀ : B ≤ B₀)
    (hg : connected e w) (hk : 0 < κ) (hs : spectralCondition e w κ) :
    risk e n ρ B ≤ ENNReal.ofReal
      (κ / (2 * curvature B₀^2) * (pseudoinverse e w hw).trace) :=
  (achieves e n hρ hp hB h₀ hg hk hs).minimax_le

include hρ in
/-- IV.7, `eq:app-bradley-terry-rate`, lower bound. Only the resistance
condition is needed in addition to connectivity. -/
theorem rate_lower (hp : 0 < p) (hB : 0 < B)
    (hC : ∀ i, ρ i ≤ C) (hg : connected e w)
    (hr : p * maxResistance e w hw ≤ c₀ * B^2) :
    let tr := (pseudoinverse e w hw).trace
    ENNReal.ofReal (tr / (Real.pi^2 * c₀ + factor C / 2)) ≤ risk e n ρ B := by
  refine le_trans ?_ (regularized_lower e n hρ hp hB hC hg)
  have hpos := maxResistance_pos e w hw hg hp
  have hf := factor_pos C
  have ht : 0 ≤ (pseudoinverse e w hw).trace :=
    (rangeInverse_posSemidef (laplacian_psd e w hw)).trace_nonneg
  apply ENNReal.ofReal_le_ofReal
  exact div_le_div_of_nonneg_left ht (by positivity)
    (add_le_add_left (mul_le_mul_of_nonneg_left
      ((div_le_iff₀ (by positivity)).mpr hr) (sq_nonneg Real.pi)) _)

include hρ in
/-- IV.7, `prop:app-bradley-terry`, matching rates in the regime
`eq:app-bradley-terry-graph-condition`. Each client index carries
an oriented edge. Indexing by edge and replicate gives the stated graph. -/
theorem rate (hp : 0 < p) (hB : 0 < B) (h₀ : B ≤ B₀)
    (hC : ∀ i, ρ i ≤ C) (hg : connected e w)
    (hr : p * maxResistance e w hw ≤ c₀ * B^2)
    (hk : 0 < κ) (hs : spectralCondition e w κ) :
    let tr := (pseudoinverse e w hw).trace
    ENNReal.ofReal (tr / (Real.pi^2 * c₀ + factor C / 2)) ≤ risk e n ρ B ∧
      risk e n ρ B ≤ ENNReal.ofReal (κ / (2 * curvature B₀^2) * tr) := by
  exact ⟨rate_lower e n hρ hp hB hC hg hr, upper e n hρ hp hB h₀ hg hk hs⟩

include hρ in
/-- With one vertex centering determines the score without any data. -/
theorem one_vertex (e₀ : ι → Edge 0) (B : ℝ) :
    risk e₀ n ρ B = 0 ∧ (pseudoinverse e₀ w hw).trace = 0 := by
  constructor
  · apply le_antisymm _ (show (0 : ℝ≥0∞) ≤ risk e₀ n ρ B from bot_le)
    rw [← ENNReal.ofReal_zero]
    apply federatedMinimaxRisk_le_const hρ 0
    intro x hx
    have hu := eq_zero_of_constant hx.1 (fun i j => by rw [show i = j by omega])
    simp [hu]
  · have hg : connected e₀ w := fun f _ j k => congrArg f (by omega)
    rw [trace_pseudoinverse e₀ w hw hg]
    simp [Matrix.trace]

section Replicates
variable {q : ℕ} [NeZero q] (N : ℕ) {δ : ι × Fin q → ℝ}
    (hδ : ∀ i, 0 ≤ δ i)
local notation "sizes" => (fun _ : ι × Fin q => N)
local notation "clients" => (e ∘ (Prod.fst : ι × Fin q → ι))
local notation "edgeW" => (fun i => ∑ j : Fin q, weights sizes δ (i,j))
local notation "edgeHW" => (fun i => Finset.sum_nonneg fun j : Fin q => fun _ =>
  weights_nonneg sizes δ (i,j))

include hδ in
/-- IV.7 with q clients per edge and the regularization in the statement
of the paper. Each client may have its own budget, including zero. -/
theorem regularized_grouped (hp : 0 < p) (hB : 0 < B) (hC : ∀ i, δ i ≤ C)
    (hg : connected e edgeW) :
    let tr := (pseudoinverse e edgeW edgeHW).trace
    let r := maxResistance e edgeW edgeHW
    ENNReal.ofReal (tr / ((Real.pi^2 + factor C / 2) * (1 + p * r / B^2))) ≤
      risk clients sizes δ B := by
  intro tr r
  have hc := (connected_grouped e (weights sizes δ) (weights_nonneg sizes δ)).mpr hg
  have hl := regularized_lower clients sizes hδ hp hB hC hc
  rw [pseudoinverse_grouped, maxResistance_grouped] at hl
  have hr : 0 < r := maxResistance_pos e edgeW edgeHW hg hp
  have hk := factor_pos C
  have ht : 0 ≤ tr := (rangeInverse_posSemidef (laplacian_psd e edgeW edgeHW)).trace_nonneg
  apply le_trans _ hl
  apply ENNReal.ofReal_le_ofReal
  change _ ≤ tr / (Real.pi^2 * (p * r / B^2) + factor C / 2)
  apply div_le_div_of_nonneg_left ht (by positivity)
  have := mul_nonneg (show 0 ≤ factor C / 2 by positivity)
    (show 0 ≤ p * r / B^2 by positivity)
  nlinarith [sq_nonneg Real.pi]

include hδ in
/-- The trace lower bound of IV.7 for q clients per edge, with the
resistance computed on the aggregated weighted graph. -/
theorem rate_grouped_lower (hp : 0 < p) (hB : 0 < B)
    (hC : ∀ i, δ i ≤ C) (hg : connected e edgeW)
    (hr : p * maxResistance e edgeW edgeHW ≤ c₀ * B^2) :
    let tr := (pseudoinverse e edgeW edgeHW).trace
    ENNReal.ofReal (tr / (Real.pi^2 * c₀ + factor C / 2)) ≤ risk clients sizes δ B := by
  have hc := (connected_grouped e (weights sizes δ) (weights_nonneg sizes δ)).mpr hg
  have h := rate_lower clients sizes hδ hp hB hC hc
    (by rw [maxResistance_grouped]; exact hr)
  dsimp only at h
  rw [pseudoinverse_grouped] at h
  exact h

include hδ in
/-- Matching bounds using only the aggregated graph Laplacian in the
hypotheses and the rate. The estimator still sees q clients on each edge. -/
theorem rate_grouped (hp : 0 < p) (hB : 0 < B) (h₀ : B ≤ B₀)
    (hC : ∀ i, δ i ≤ C) (hg : connected e edgeW)
    (hr : p * maxResistance e edgeW edgeHW ≤ c₀ * B^2)
    (hk : 0 < κ) (hs : spectralCondition e edgeW κ) :
    let tr := (pseudoinverse e edgeW edgeHW).trace
    ENNReal.ofReal (tr / (Real.pi^2 * c₀ + factor C / 2)) ≤ risk clients sizes δ B ∧
      risk clients sizes δ B ≤ ENNReal.ofReal (κ / (2 * curvature B₀^2) * tr) := by
  have hc := (connected_grouped e (weights sizes δ) (weights_nonneg sizes δ)).mpr hg
  have h := rate clients sizes hδ hp hB h₀ hC hc
    (by rw [maxResistance_grouped]; exact hr) hk
    (by unfold spectralCondition; rw [grouped]; exact hs)
  dsimp only at h
  rw [pseudoinverse_grouped] at h
  exact h

end Replicates


end ComparisonGraph
end FormalDP
end
