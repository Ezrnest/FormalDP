import FormalDP.PrivateStatistics.Mechanisms.GaussianMeanMoments
import FormalDP.Papers.FederatedVanTrees.Protocol.OneRound
import FormalDP.Papers.FederatedVanTrees.BayesianRisk.Rates

/-!
# One round of weighted private vector averages

Every site computes a vector statistic with the same mean. The weight
is the precision from IV.1. A site with no records or no budget is
given weight zero. A measurable inverse of the moment map may be used
after averaging, with a bound on its error only on the parameter set.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
open FedRate
namespace WeightedMeans
variable {p N : ℕ} {β v D : ℝ}

def cost (p : ℕ) (v D : ℝ) := v + D^2 / (2 * p)

theorem weight_bound (hp : 0 < p) (hn : 0 < N) (hb : 0 < β) (hv : 0 ≤ v) (D : ℝ) :
    precision p N β * (v / N + D^2 / (2 * (N : ℝ)^2 * β)) ≤ cost p v D / p := by
  rw [mul_add,cost,add_div]
  refine add_le_add ?_ ?_
  · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity : 0 ≤ v / N)).trans ?_
    exact le_of_eq (by field_simp)
  · refine (mul_le_mul_of_nonneg_right (min_le_right _ _)
      (by positivity : 0 ≤ D^2 / (2 * (N : ℝ)^2 * β))).trans ?_
    exact le_of_eq (by field_simp)

theorem coordinate {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → E p} (hf : Measurable f) (j : Fin p) (hp : 0 < p)
    (hβ : 0 ≤ β) {m : ℝ} (hv : 0 ≤ v) (h : MeanVariance μ (fun x => f x j) m v)
    (D : ℝ) (N : ℕ) :
    MeanVariance ((iidLaw μ N).bind (privateAverage f hf D N β).kernel)
      (fun z => precision p N β * z j) (precision p N β * m)
      (precision p N β * (cost p v D / p)) := by
  by_cases hn : 0 < N
  · rcases hβ.eq_or_lt with he|hb
    · have hw : precision p N β = 0 := by
        rw [← he,precision,zero_mul,zero_div,min_eq_right (by positivity)]
      simp only [hw,zero_mul]
      exact MeanVariance.constant _ _
    rw [privateAverage,ite_eq_left hb]
    apply ((boundedGaussianMean_moments hf hn hb j h).scale (precision p N β)).mono
    rw [sq,mul_assoc]
    exact mul_le_mul_of_nonneg_left (weight_bound hp hn hb hv D)
      (precision_nonneg (by positivity) (by positivity) hβ)
  · have hw : precision p N β = 0 := by simp [precision,Nat.eq_zero_of_not_pos hn]
    simp only [hw,zero_mul]
    exact MeanVariance.constant _ _

variable {ι : Type*} [Fintype ι] {n : ι → ℕ} {ρ : ι → ℝ}

def average (w : ι → ℝ) (z : ι → E p) : E p := (∑ i, w i)⁻¹ • ∑ i, w i • z i

theorem measurable_average (w : ι → ℝ) : Measurable (average (p := p) w) := by
  unfold average
  fun_prop

theorem risk (hp : 0 < p) {P : ι → Measure (E p)} [∀ i, IsProbabilityMeasure (P i)]
    (w : ι → ℝ) (hw : 0 < ∑ i, w i) {θ : E p} {C : ℝ}
    (h : ∀ j i, MeanVariance (P i) (fun z => w i * z j) (w i * θ j) (w i * (C / p))) :
    (∫⁻ z, ENNReal.ofReal (‖average w z - θ‖^2) ∂Measure.pi P) ≤
      ENNReal.ofReal (C / ∑ i, w i) := by
  have ha (j : Fin p) : MeanVariance (Measure.pi P) (fun z => average w z j)
      (θ j) (C / p / ∑ i, w i) := by
    have hh := (MeanVariance.sum_pi (h j)).scale (∑ i, w i)⁻¹
    simp only [← Finset.sum_mul] at hh
    simp only [average,PiLp.smul_apply,smul_eq_mul,WithLp.ofLp_sum,Finset.sum_apply]
    convert! hh using 1 <;> field_simp
  have hb := MeanVariance.vector_risk (T := average w) (θ := θ)
    (e := fun _ => C / p / ∑ i, w i) ha
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hb
  convert! hb using 2
  field_simp

variable [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)] {Θ Y : Type*}
    [NormedAddCommGroup Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]

/-- IV.1 precision weighting for any bounded moment vector with a
measurable readout. For large error the same transcript can be ignored. -/
theorem achieves (hp : 0 < p) (n : ι → ℕ) (hρ : ∀ i, 0 ≤ ρ i)
    (U : Set Θ) (μ : Θ → (i : ι) → Measure (X i)) [∀ θ i, IsProbabilityMeasure (μ θ i)]
    (ψ : Θ → Y) {A : ℝ} (hA : ∀ θ ∈ U, ‖ψ θ‖^2 ≤ A)
    (f : ∀ i, X i → E p) (hf : ∀ i, Measurable (f i)) (hD : 0 ≤ D)
    (hd : ∀ i, DiameterLE (f i) D) (m : Θ → E p) (hv : 0 ≤ v)
    (hm : ∀ θ ∈ U, ∀ i j, MeanVariance (μ θ i) (fun x => f i x j) (m θ j) v)
    (T : E p → Y) (hT : Measurable T) {c : ℝ} (hc : 0 ≤ c)
    (hl : ∀ θ ∈ U, ∀ y, ‖T y - ψ θ‖^2 ≤ c * ‖y - m θ‖^2) :
    OneRound.Achieves (X := X) (E p) n ρ U (fun θ i => iidLaw (μ θ i) (n i)) ψ
      (ENNReal.ofReal (capped A (c * cost p v D) (∑ i, precision p (n i) (ρ i)))) := by
  let w (i : ι) := precision p (n i) (ρ i)
  let K (i : ι) := privateAverage (f i) (hf i) D (n i) (ρ i)
  have hk (i : ι) : IsZCDP (K i) (ρ i) := privateAverage_zcdp _ hD (hd i) _ (hρ i)
  by_cases h : capped A (c * cost p v D) (∑ i, w i) = A
  · rw [show (∑ i, precision p (n i) (ρ i)) = ∑ i, w i from rfl, h]
    apply OneRound.achieves K hk (fun _ => 0) measurable_const
    intro θ hθ
    rw [lintegral_const,measure_univ,mul_one,zero_sub,norm_neg]
    exact ENNReal.ofReal_le_ofReal (hA _ hθ)
  have hw : 0 < ∑ i, w i := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ =>
      precision_nonneg (by positivity) (by positivity) (hρ i)) ?_
    exact fun he => h (ite_eq_left he.symm)
  have he : capped A (c * cost p v D) (∑ i, w i) = c * (cost p v D / ∑ i, w i) := by
    rw [capped, ite_eq_right hw.ne'] at h ⊢
    rw [min_eq_right (le_of_not_ge (fun hge => h (min_eq_left hge))),mul_div_assoc]
  rw [show (∑ i, precision p (n i) (ρ i)) = ∑ i, w i from rfl,he]
  apply OneRound.achieves K hk (T ∘ average w) (hT.comp (measurable_average w))
  intro θ hθ
  let P (i : ι) := (iidLaw (μ θ i) (n i)).bind (K i).kernel
  have hh := risk hp (P := P) w hw (θ := m θ) (C := cost p v D)
    (fun j i => coordinate (hf i) j hp (hρ i) hv (hm θ hθ i j) D (n i))
  rw [ENNReal.ofReal_mul hc]
  refine le_trans ?_ (mul_le_mul_right hh (ENNReal.ofReal c))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  rw [← ENNReal.ofReal_mul hc]
  exact ENNReal.ofReal_le_ofReal (hl _ hθ (average w z))

end WeightedMeans
end FormalDP
end
