import FormalDP.Papers.FiniteSample.FederatedRates
import FormalDP.PrivateStatistics.FederatedProtocol

/-! Conversion of a transcript profile bound into an interval risk lower bound. -/

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace FormalDP

private theorem ENNReal_ofReal_half_eq : ENNReal.ofReal (1 / 2) = 1 / 2 := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
  norm_num

private theorem ENNReal_one_sub_half_eq : (1 - 1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
  rw [← ENNReal_ofReal_half_eq, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
  congr 1
  norm_num

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {PublicSeed Message : Type*} [MeasurableSpace PublicSeed] [MeasurableSpace Message]
  {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
  {PrivateSeed : ι → Type*} [∀ i, MeasurableSpace (PrivateSeed i)] {n : ι → ℕ}

/-- Conditional on the uniform transcript comparison, every measurable
readout incurs interval risk at the smaller of the interval and profile scales.
The cutoff can be the full interval radius for an identically zero profile. -/
theorem FederatedProtocol.intervalRisk_lower_of_profile
    (P : FederatedProtocol PublicSeed PrivateSeed X Message n)
    (ν : ℝ → (i : ι) → Measure (Dataset (X i) (n i))) [∀ θ i, IsProbabilityMeasure (ν θ i)]
    (b w a : ι → ℝ) (hb : ∀ i, 0 ≤ b i) (hw : ∀ i, 0 ≤ w i)
    (θ₀ h x C : ℝ) (hC : 1 ≤ C) (hx : 0 ≤ x) (hx' : x ≤ h)
    (hprofile : federatedRateProfile b w a x ≤ 1)
    (hTV : ∀ t ∈ Set.Icc (0 : ℝ) h,
      probabilityTV (P.outputLaw (ν (θ₀ - t / 2))) (P.outputLaw (ν (θ₀ + t / 2))) ≤
        ENNReal.ofReal (Real.sqrt (C * federatedRateProfile b w a t)))
    (readout : PublicSeed × (ℕ → ι × Message) → ℝ) (hr : Measurable readout) :
    ENNReal.ofReal (x ^ 2 / (256 * C ^ 2)) ≤
      ⨆ θ : Set.Icc (θ₀ - h) (θ₀ + h), P.readoutRisk (ν θ.val) readout θ.val := by
  have hCp : 0 < C := zero_lt_one.trans_le hC
  let c := 1 / (4 * C)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hc1 : c ≤ 1 := by
    apply (div_le_one₀ (by positivity : 0 < 4 * C)).2
    linarith
  let t := c * x
  have ht : 0 ≤ t := mul_nonneg hc hx
  have htx : t ≤ x := by simpa [t] using mul_le_mul_of_nonneg_right hc1 hx
  have hth : t ≤ h := htx.trans hx'
  have hscale : federatedRateProfile b w a t ≤ c := by
    have hs := federatedRateProfile_scale_le b w a hb hw hc hc1 (t := x)
    exact hs.trans (by simpa using mul_le_mul_of_nonneg_left hprofile hc)
  have hcut : C * federatedRateProfile b w a t ≤ 1 / 4 := by
    exact (mul_le_mul_of_nonneg_left hscale hCp.le).trans_eq (by dsimp [c]; field_simp)
  have hhTV : probabilityTV (P.outputLaw (ν (θ₀ - t / 2)))
      (P.outputLaw (ν (θ₀ + t / 2))) ≤ 1 / 2 := by
    refine (hTV t ⟨ht, hth⟩).trans ?_
    rw [← ENNReal_ofReal_half_eq]
    apply ENNReal.ofReal_le_ofReal
    exact (Real.sqrt_le_iff).2 ⟨by norm_num, by linarith⟩
  have hpair := P.readoutRisk_pair_lower (ν (θ₀ - t / 2)) (ν (θ₀ + t / 2))
    readout hr (θ₀ - t / 2) (θ₀ + t / 2) hhTV
  have hd : dist (θ₀ - t / 2) (θ₀ + t / 2) = t := by
    rw [Real.dist_eq, show θ₀ - t / 2 - (θ₀ + t / 2) = -t by ring, abs_neg, abs_of_nonneg ht]
  rw [hd, ENNReal_one_sub_half_eq, ← ENNReal.ofReal_mul (by positivity)] at hpair
  let I := Set.Icc (θ₀ - h) (θ₀ + h)
  let R := ⨆ θ : I, P.readoutRisk (ν θ.val) readout θ.val
  have Rlo : P.readoutRisk (ν (θ₀ - t / 2)) readout (θ₀ - t / 2) ≤ R := by
    exact le_iSup (fun θ : I => P.readoutRisk (ν θ.val) readout θ.val)
      ⟨θ₀ - t / 2, by constructor <;> linarith⟩
  have Rhi : P.readoutRisk (ν (θ₀ + t / 2)) readout (θ₀ + t / 2) ≤ R := by
    exact le_iSup (fun θ : I => P.readoutRisk (ν θ.val) readout θ.val)
      ⟨θ₀ + t / 2, by constructor <;> linarith⟩
  have ht' : t ^ 2 / 4 * (1 / 2) = 2 * (x ^ 2 / (256 * C ^ 2)) := by
    dsimp [t, c]
    field_simp
    ring
  rw [ht', ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat] at hpair
  exact (ENNReal.mul_le_mul_iff_right (a := 2) (by norm_num) (by norm_num)).1
    (hpair.trans (by rw [two_mul]; exact add_le_add Rlo Rhi))

/-- A relabeled positive-test probability with slope at most one remains
uniformly interior around the designated center. Only the active sites
require the corresponding midpoint condition. -/
theorem federatedPrevalence_affine_internal {ι : Type*} (p s : ι → ℝ) (active : ι → Prop)
    {ζ : ℝ} (hζ : 0 < ζ)
    (hs : ∀ i, active i → s i ∈ Set.Icc (0 : ℝ) 1)
    (hp : ∀ i, active i → p i ∈ Set.Icc ζ (1 - ζ))
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ ζ) :
    ∀ i, active i →
      p i - s i * (t / 2) ∈ Set.Icc (ζ / 2) (1 - ζ / 2) ∧
      p i + s i * (t / 2) ∈ Set.Icc (ζ / 2) (1 - ζ / 2) := by
  intro i hi
  have hs₀ := mul_nonneg (hs i hi).1 (by linarith : 0 ≤ t / 2)
  have hs₁ : s i * (t / 2) ≤ ζ / 2 :=
    (mul_le_of_le_one_left (by linarith) (hs i hi).2).trans (by linarith)
  obtain ⟨hlo, hhi⟩ := hp i hi
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

end FormalDP
end
