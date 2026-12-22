import FormalDP.Papers.FiniteSample.FederatedPrevalenceLower
import FormalDP.Papers.FiniteSample.FederatedMultiplicative

/-! The affine diagnostic model in the complete-transcript experiment. -/

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- The actual sampled binary test outcomes at one site. -/
def federatedPrevalenceSiteLaw (n : ι → ℕ) (p : ι → ℝ →ᵃ[ℝ] ℝ) (θ₀ h : ℝ)
    (hp : ∀ θ ∈ Icc (θ₀ - h) (θ₀ + h), ∀ i, p i θ ∈ Icc (0 : ℝ) 1)
    (θ : Icc (θ₀ - h) (θ₀ + h)) (i : ι) : Measure (Dataset Bool (n i)) :=
  bernoulliSampleLaw (n i) ⟨p i θ.val, hp θ.val θ.property i⟩

instance (n : ι → ℕ) (p : ι → ℝ →ᵃ[ℝ] ℝ) (θ₀ h : ℝ)
    (hp : ∀ θ ∈ Icc (θ₀ - h) (θ₀ + h), ∀ i, p i θ ∈ Icc (0 : ℝ) 1)
    (θ : Icc (θ₀ - h) (θ₀ + h)) (i : ι) :
    IsProbabilityMeasure (federatedPrevalenceSiteLaw n p θ₀ h hp θ i) := by
  unfold federatedPrevalenceSiteLaw
  infer_instance

private theorem affine_eval_centered (p : ℝ →ᵃ[ℝ] ℝ) (θ₀ θ : ℝ) :
    p θ = p θ₀ + p.linear 1 * (θ - θ₀) := by
  have h := p.linearMap_vsub θ θ₀
  change p.linear (θ - θ₀) = p θ - p θ₀ at h
  have hlin : p.linear (θ - θ₀) = (θ - θ₀) * p.linear 1 := by
    nth_rw 1 [show θ - θ₀ = (θ - θ₀) • (1 : ℝ) by simp]
    rw [LinearMap.map_smul, smul_eq_mul]
  rw [hlin] at h
  linarith only [h, mul_comm (θ - θ₀) (p.linear 1)]

variable {PublicSeed Message : Type*} [MeasurableSpace PublicSeed] [MeasurableSpace Message]
  {PrivateSeed : ι → Type*} [∀ i, MeasurableSpace (PrivateSeed i)] {n : ι → ℕ}
  (P : FederatedProtocol PublicSeed PrivateSeed (fun _ : ι => Bool) Message n)

/-- The lower rate for the positive-test model as an affine
probability, with the diagnostic labels relabeled to nonnegative slopes. -/
theorem FederatedProtocol.prevalenceRisk_rate_lower
    {ε δ : ι → ℝ} (hP : P.IsPrivate ε δ)
    (hn : ∀ i, 0 < n i) (hε : ∀ i, 0 ≤ ε i) (hδ : ∀ i, 0 ≤ δ i)
    (p : ι → ℝ →ᵃ[ℝ] ℝ) (θ₀ h ζ : ℝ) (hh : 0 < h) (hh1 : h ≤ 1)
    (hζ : 0 < ζ) (hζ1 : ζ ≤ 1 / 2)
    (hs : ∀ i, (p i).linear 1 ∈ Icc (0 : ℝ) 1)
    (ha : ∀ i, 0 < (p i).linear 1 → (ε i ≠ 0 ∨ δ i ≠ 0) → p i θ₀ ∈ Icc ζ (1 - ζ))
    (hp : ∀ θ ∈ Icc (θ₀ - h) (θ₀ + h), ∀ i, p i θ ∈ Icc (0 : ℝ) 1)
    (readout : PublicSeed × (ℕ → ι × Message) → ℝ) (hr : Measurable readout) :
    let b (i : ι) := ((p i).linear 1) ^ 2 * federatedMultiplicativeWeight (n i) (ε i)
    let w (i : ι) := ((p i).linear 1) ^ 2 * federatedFisherWeight (n i) (δ i)
    let c (i : ι) := (p i).linear 1 * federatedTransportWeight (n i) (δ i)
    let C := 128 / (ζ / 2) ^ 4
    ENNReal.ofReal (ζ ^ 2 / (256 * C ^ 2) * (federatedCappedRadius b w c h) ^ 2) ≤
      ⨆ θ : Icc (θ₀ - h) (θ₀ + h),
        P.readoutRisk (federatedPrevalenceSiteLaw n p θ₀ h hp θ) readout θ.val := by
  let s (i : ι) := (p i).linear 1
  let a (i : ι) := p i θ₀
  have hv (θ : ℝ) (hθ : θ ∈ Icc (θ₀ - h) (θ₀ + h)) (i : ι) :
      a i + s i * (θ - θ₀) ∈ Icc (0 : ℝ) 1 := by
    change p i θ₀ + (p i).linear 1 * (θ - θ₀) ∈ _
    rw [← affine_eval_centered]
    exact hp θ hθ i
  have hbase := P.affineBernoulliRisk_rate_lower hP hn hε hδ a s θ₀ h ζ hh hh1
    hζ hζ1 hs ha hv readout hr
  refine hbase.trans (iSup_le fun θ => ?_)
  refine le_trans ?_ (le_iSup (fun θ : Icc (θ₀ - h) (θ₀ + h) =>
    P.readoutRisk (federatedPrevalenceSiteLaw n p θ₀ h hp θ) readout θ.val) θ)
  have hEq : (fun i => bernoulliSampleLaw (n i)
      (federatedAffineBernoulliParameter a s θ₀ θ.val i)) =
      federatedPrevalenceSiteLaw n p θ₀ h hp θ := by
    funext i
    congr 1
    apply Subtype.ext
    rw [federatedAffineBernoulliParameter_eq a s θ₀ θ.val i (hv θ.val θ.property i)]
    exact (affine_eval_centered (p i) θ₀ θ.val).symm
  rw [hEq]

end FormalDP
end
