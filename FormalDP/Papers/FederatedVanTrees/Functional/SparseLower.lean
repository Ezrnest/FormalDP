import FormalDP.PrivateStatistics.FederatedCoupling
import FormalDP.Statistics.Models.SparseObservation
import FormalDP.Statistics.Models.GridSignals
import FormalDP.Papers.FederatedVanTrees.Functional.WeakSobolevRates

/-!
# An additional privacy obstruction under spatial L² control alone

Only the mean must belong to the Sobolev ball. Each realization may
concentrate its energy on a small, random part of the domain. The
private record includes all the measurement locations. The reference
experiment uses the same locations with unit Gaussian noise alone.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
open Resolution TrigonometricSystem Sobolev RandomCurve

namespace CurveRates
variable {p m : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {ρ : ι → ℝ} {a s B L α R : ℝ}

section
variable {X : Type} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X}
    {S : Set (RegressionFunction μ)} {w : X → ℝ}
    (hw : Measurable w) (h0 : ∀ t, ∀ᵐ x ∂μ, w x ≠ t)
    (hu : ∀ x, w x ∈ Set.Icc (0:ℝ) 1) (hB : 0 ≤ B)
    (Q : ι → Measure X) [∀ i, IsProbabilityMeasure (Q i)]
    (k n : ι → ℕ) (hρ : ∀ i, 0 ≤ ρ i)
include hw h0 hu hρ

include hB in
/-- A finite-sample lower bound for any sign cube in the mean class.
Each curve uses one of m equal-energy cells, chosen afresh per curve. -/
theorem sparse_cube [NeZero m] (hp : 24 ≤ p) (ha : 0 < a) (V : OrthonormalFeatures μ p)
    (hS : ∀ v, V.regression (SignCube.vertex a v) ∈ S)
    (hs : ((m:ℝ)-1) * ((p:ℝ)*a^2) ≤ B^2)
    (hd : 32 * (∑ i, Real.sqrt (ρ i) * (n i * ((k i:ℝ) / m))) ≤ Real.sqrt p) :
    ENNReal.ofReal ((p:ℝ)*a^2/64) ≤ independentRiskOn S B Q k n ρ := by
  let f (v : Fin p → Bool) := V.regression (SignCube.vertex a v)
  have he (v) : ((m:ℝ)-1) * ‖(f v).toLp‖^2 ≤ B^2 := by
    rw [show f v = _ from rfl,OrthonormalFeatures.toLp_regression,V.norm_synthesis,
      SignCube.norm_sq]
    exact hs
  choose c hc h using fun v => SparseCurve.exists_admissible (f v) (hS v) hw h0 hu hB (he v)
  exact federatedMinimaxRisk_sign hp ha n hρ (admissible S B)
    (fun P i => P.independent (Q i) (k i)) (fun P => P.mean.toLp)
    (fun v => SparseCurve.law (f v) (hc v)) (fun v => (h v).1)
    V.synthesis.adjoint V.synthesis.adjoint.continuous.measurable
    (fun v y => V.loss (SignCube.vertex a v) y)
    (fun i => iidLaw (FeatureRegression.input (Q i) 1) (k i))
    (fun v i => SparseCurve.observation (f v) (hc v) (Q i) (k i)) hd

/-- With m the ceiling of p^s, the admissibility condition uses
m-1 ≤ p^s and the record comparison uses m ≥ p^s. -/
theorem sparse_of_blocks (hB' : 0 < B) (hL : 0 < L)
    (hS : HasSpectralBlocks S s L) (hp : 24 ≤ p)
    (hd : 32 * (∑ i, Real.sqrt (ρ i) * (n i * (k i:ℝ))) ≤ (p:ℝ)^s * Real.sqrt p) :
    ENNReal.ofReal (min L (B^2) / (p:ℝ)^s / 64) ≤ independentRiskOn S B Q k n ρ := by
  let m := ⌈(p:ℝ)^s⌉₊
  have hp' : 0 < p := by omega
  have hs : 0 < (p:ℝ)^s := by positivity
  have hm : 0 < m := Nat.ceil_pos.mpr hs
  letI : NeZero m := ⟨hm.ne'⟩
  have hb : 0 < min L (B^2) := by positivity
  obtain ⟨V,hV⟩ := hS p hp'
  rw [← radius_sq hp' s hb]
  apply sparse_cube (m := m) hw h0 hu hB'.le Q k n hρ hp (radius_pos hp' s hb) V
  · intro v
    apply hV
    rw [SignCube.norm_sq,radius_sq hp' s hb]
    exact div_le_div_of_nonneg_right (min_le_left _ _) hs.le
  · rw [radius_sq hp' s hb]
    refine le_trans (mul_le_mul_of_nonneg_right
      (sub_le_iff_le_add.mpr (Nat.ceil_lt_add_one hs.le).le) (by positivity)) ?_
    rw [mul_div_cancel₀ _ hs.ne']
    exact min_le_right _ _
  · simp only [← mul_div_assoc,← Finset.sum_div]
    rw [div_le_iff₀ (by positivity),mul_comm (Real.sqrt _)]
    exact hd.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Real.sqrt_nonneg _))

end

theorem sparse_interval {S : Set (RegressionFunction (uniform 1))}
    (hS : HasSpectralBlocks S (2*α) L) (hL : 0 < L) (hB : 0 < B)
    (Q : ι → Measure (Box 1)) [∀ i, IsProbabilityMeasure (Q i)]
    (k n : ι → ℕ) (hρ : ∀ i, 0 ≤ ρ i) (hp : 24 ≤ p)
    (hd : 32 * (∑ i, Real.sqrt (ρ i) * (n i * (k i:ℝ))) ≤ (p:ℝ)^(2*α) * Real.sqrt p) :
    ENNReal.ofReal (min L (B^2) / (p:ℝ)^(2*α) / 64) ≤ independentRiskOn S B Q k n ρ := by
  have h0 (t : ℝ) : ∀ᵐ x ∂uniform 1, GridSignals.coord x ≠ t :=
    GridSignals.coord_preserving.quasiMeasurePreserving.ae
      ((volume.restrict unitInterval).ae_ne t)
  exact sparse_of_blocks GridSignals.coord_continuous.measurable h0
    (fun x => (x 0).property) Q k n hρ hB hL hS hp hd

end CurveRates

namespace WeakSobolevRates
open CurveRates
variable {p : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {ρ : ι → ℝ} {B α R : ℝ}

/-- The extra lower bound applies even to a uniform private design
and to arbitrary heterogeneous choices of measurement distributions. -/
theorem independent_sparse (hα : 0 ≤ α) (hR : 0 < R) (hB : 0 < B)
    (Q : ι → Measure (Box 1)) [∀ i, IsProbabilityMeasure (Q i)]
    (k n : ι → ℕ) (hρ : ∀ i, 0 ≤ ρ i) (hp : 24 ≤ p)
    (hd : 32 * (∑ i, Real.sqrt (ρ i) * (n i * (k i:ℝ))) ≤ (p:ℝ)^(2*α) * Real.sqrt p) :
    ENNReal.ofReal (min (R^2 / weakConstant 1 α) (B^2) / (p:ℝ)^(2*α) / 64) ≤
      independentRiskOn (weakBall 1 α R) B Q k n ρ := by
  have hs := weak_interval hα R
  rw [one_div,inv_div] at hs
  exact sparse_interval hs (div_pos (pow_pos hR _) (weakConstant_pos 1 hα)) hB Q k n hρ hp hd

end WeakSobolevRates
end FormalDP
end
