import FormalDP.Papers.FederatedVanTrees.Comparisons.BradleyTerry

/-!
# The unweighted graph formula in the homogeneous rate table

A uniform positive change of edge weights divides every resistance
and the trace of the pseudoinverse by the same factor. The ratios
between positive eigenvalues are unchanged.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
open Directional CenteredCoordinates LogisticCriterion FedRate
namespace ComparisonGraph
variable {p : ℕ} {ι : Type*} [Fintype ι] (e : ι → Edge p)
local notation "Full" => Matrix (Fin (p+1)) (Fin (p+1)) ℝ

section Scaling
variable (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hg : connected e w) {c : ℝ} (hc : 0 < c)

theorem laplacian_scale (c : ℝ) : laplacian e (c • w) = c • laplacian e w := by
  simp only [laplacian,design,Pi.smul_apply,Finset.smul_sum,smul_smul,smul_eq_mul]

theorem reduced_scale (c : ℝ) : reduced e (c • w) = c • reduced e w := by
  simp only [reduced,design,Pi.smul_apply,Finset.smul_sum,smul_smul,smul_eq_mul]

include hc
omit [Fintype ι] in
theorem connected_scale : connected e (c • w) ↔ connected e w := by
  simp only [connected, Pi.smul_apply, smul_eq_mul, mul_pos_iff_of_pos_left hc]

theorem spectralCondition_scale (κ : ℝ) : spectralCondition e (c • w) κ ↔ spectralCondition e w κ := by
  let u := Units.mk0 c hc.ne'
  have hs (r : ℝ) : c * r ∈ spectrum ℝ (laplacian e (c • w)) ↔
      r ∈ spectrum ℝ (laplacian e w) := by
    rw [laplacian_scale]
    exact spectrum.smul_mem_smul_iff (r := u)
  constructor
  · intro h r hr hr' s hs' hs''
    simpa only [mul_div_mul_left _ _ hc.ne'] using
      h (c*r) ((hs r).mpr hr) (mul_pos hc hr') (c*s) ((hs s).mpr hs') (mul_pos hc hs'')
  · intro h r hr hr' s ht ht'
    have hm (r : ℝ) : c * (r / c) = r := mul_div_cancel₀ _ hc.ne'
    have h₁ := (hs (r/c)).mp (by rwa [hm])
    have h₂ := (hs (s/c)).mp (by rwa [hm])
    simpa only [div_div_div_cancel_right₀ hc.ne'] using
      h (r/c) h₁ (div_pos hr' hc) (s/c) h₂ (div_pos ht' hc)

include hg

theorem pseudoinverse_scale (hw' : ∀ i, 0 ≤ (c • w) i) :
    pseudoinverse e (c • w) hw' = c⁻¹ • pseudoinverse e w hw := by
  have hh := (connected_iff e w hw).mp hg
  have hi : (c • reduced e w)⁻¹ = c⁻¹ • (reduced e w)⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc.ne', one_smul,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hh.det_pos.ne')]
  rw [pseudoinverse_eq e (c • w) hw' ((connected_scale e w hc).mpr hg),
    pseudoinverse_eq e w hw hg, reduced_scale, hi, Matrix.mul_smul, Matrix.smul_mul]

theorem resistance_scale (hw' : ∀ i, 0 ≤ (c • w) i) (a : Edge p) :
    resistance e (c • w) hw' a = c⁻¹ * resistance e w hw a := by
  rw [resistance,resistance,pseudoinverse_scale e w hw hg hc,op,op,map_smul,
    smul_apply,real_inner_smul_right]

theorem maxResistance_scale [Nonempty ι] (hw' : ∀ i, 0 ≤ (c • w) i) :
    maxResistance e (c • w) hw' = c⁻¹ * maxResistance e w hw := by
  unfold maxResistance
  simp_rw [resistance_scale e w hw hg hc]
  apply le_antisymm
  · apply Finset.sup'_le
    intro i _
    exact mul_le_mul_of_nonneg_left (resistance_le e w hw i) (by positivity)
  · obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i => resistance e w hw (e i))
    rw [he]
    exact Finset.le_sup' (fun i => c⁻¹ * resistance e w hw (e i)) hi

end Scaling
section Homogeneous
variable [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {q : ℕ} [NeZero q] {N : ℕ} {ρ C B B₀ κ c₀ : ℝ}
local notation "unitW" => (1 : ι → ℝ)
local notation "unitHW" => (fun _ : ι => (zero_le_one : (0 : ℝ) ≤ 1))
local notation "cost" => (1 / (N : ℝ) + 1 / (ρ * (N : ℝ)^2))

local notation "uniform" => (fun i : ι => ∑ j : Fin q,
  weights (fun _ => N) (fun _ => ρ) (i,j))
local notation "uniformHW" => (fun i => Finset.sum_nonneg fun j _ =>
  weights_nonneg (fun _ => N) (fun _ => ρ) (i,j))

omit [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
private theorem homogeneous_graph (hn : 0 < N) (hρ : 0 < ρ)
    (hg : connected e unitW)
    (hr : p * maxResistance e unitW unitHW / q * cost ≤ c₀ * B^2) :
    connected e uniform ∧
    p * maxResistance e uniform uniformHW ≤ c₀ * B^2 ∧
    (pseudoinverse e uniform uniformHW).trace = (pseudoinverse e unitW unitHW).trace / q * cost ∧
    ∀ κ, spectralCondition e uniform κ ↔ spectralCondition e unitW κ := by
  let c := (q : ℝ) * cost⁻¹
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne _)
  have hc : 0 < c := by unfold c; positivity
  have he : (fun i : ι => ∑ j : Fin q,
      weights (fun _ => N) (fun _ => ρ) (i,j)) = c • unitW := by
    funext i
    simp [weights,weight,hn,hρ,c]
  have hm : connected e (fun i : ι => ∑ j : Fin q,
      weights (fun _ => N) (fun _ => ρ) (i,j)) := by
    rw [he]
    exact (connected_scale e unitW hc).mpr hg
  have hi (x : ℝ) : c⁻¹ * x = x / q * cost := by
    simp only [c,mul_inv_rev,inv_inv,div_eq_mul_inv]
    ring
  have hu (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (h : w = c • unitW) :
      p * maxResistance e w hw ≤ c₀ * B^2 ∧
      (pseudoinverse e w hw).trace = (pseudoinverse e unitW unitHW).trace / q * cost := by
    subst w
    rw [maxResistance_scale e unitW unitHW hg hc, pseudoinverse_scale e unitW unitHW hg hc,
      Matrix.trace_smul, smul_eq_mul, hi, hi]
    refine ⟨?_,rfl⟩
    convert hr using 1
    ring
  have ha := hu _ (fun i => Finset.sum_nonneg fun j _ =>
    weights_nonneg (fun _ => N) (fun _ => ρ) (i,j)) he
  refine ⟨hm, ha.1, ha.2, fun κ => ?_⟩
  rw [he]
  exact spectralCondition_scale e unitW hc κ

/-- Homogeneous IV.7 lower bound in unit-weight graph coordinates.
The edge resistance condition alone suffices on a connected graph. -/
theorem rate_homogeneous_lower (hp : 0 < p) (hB : 0 < B)
    (hn : 0 < N) (hρ : 0 < ρ) (hC : ρ ≤ C)
    (hg : connected e unitW)
    (hr : p * maxResistance e unitW unitHW / q * cost ≤ c₀ * B^2) :
    let tr := (pseudoinverse e unitW unitHW).trace / q * cost
    let R := risk (e ∘ (Prod.fst : ι × Fin q → ι)) (fun _ => N) (fun _ => ρ) B
    ENNReal.ofReal (tr / (Real.pi^2 * c₀ + factor C / 2)) ≤ R := by
  obtain ⟨hm, hr', ht, _⟩ := homogeneous_graph e hn hρ hg hr
  have H := rate_grouped_lower e N (fun _ : ι × Fin q => hρ.le) hp hB
    (fun _ => hC) hm hr'
  dsimp only at H
  rw [ht] at H
  exact H

/-- The graph row of `tab:known-rates-full-transcript`. Conditions and
bounds are expressed using the graph with unit edge weights. Every
edge has q clients with the same positive sample size and budget. -/
theorem rate_homogeneous (hp : 0 < p) (hB : 0 < B) (h₀ : B ≤ B₀)
    (hn : 0 < N) (hρ : 0 < ρ) (hC : ρ ≤ C)
    (hg : connected e unitW)
    (hr : p * maxResistance e unitW unitHW / q * cost ≤ c₀ * B^2)
    (hk : 0 < κ) (hs : spectralCondition e unitW κ) :
    let tr := (pseudoinverse e unitW unitHW).trace / q * cost
    let R := risk (e ∘ (Prod.fst : ι × Fin q → ι)) (fun _ => N) (fun _ => ρ) B
    ENNReal.ofReal (tr / (Real.pi^2 * c₀ + factor C / 2)) ≤ R ∧
      R ≤ ENNReal.ofReal (κ / (2 * curvature B₀^2) * tr) := by
  obtain ⟨hm, hr', ht, hs'⟩ := homogeneous_graph e hn hρ hg hr
  have H := rate_grouped e N (fun _ : ι × Fin q => hρ.le) hp hB h₀
    (fun _ => hC) hm hr' hk ((hs' κ).mpr hs)
  dsimp only at H
  rw [ht] at H
  exact H

end Homogeneous

end ComparisonGraph
end FormalDP
end
