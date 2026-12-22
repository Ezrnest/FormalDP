import FormalDP.Papers.FiniteSample.FederatedLower
import FormalDP.PrivateStatistics.FederatedBernoulliComparison

/-! Lower bounds for affine Bernoulli federated experiments. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- The Bernoulli probability on the parameter interval, with endpoint
extension to all real parameters for use as a family of probability laws. -/
def federatedAffineBernoulliParameter (a s : ι → ℝ) (center θ : ℝ) (i : ι) : Set.Icc (0 : ℝ) 1 :=
  ⟨max 0 (min 1 (a i + s i * (θ - center))), le_max_left _ _,
    max_le zero_le_one (min_le_left _ _)⟩

omit [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem federatedAffineBernoulliParameter_eq (a s : ι → ℝ) (center θ : ℝ) (i : ι)
    (h : a i + s i * (θ - center) ∈ Set.Icc (0 : ℝ) 1) :
    (federatedAffineBernoulliParameter a s center θ i).val = a i + s i * (θ - center) := by
  simp [federatedAffineBernoulliParameter, min_eq_right h.2, max_eq_right h.1]

variable {PublicSeed Message : Type*} [MeasurableSpace PublicSeed] [MeasurableSpace Message]
  {PrivateSeed : ι → Type*} [∀ i, MeasurableSpace (PrivateSeed i)] {n : ι → ℕ}
  (P : FederatedProtocol PublicSeed PrivateSeed (fun _ : ι => Bool) Message n)

set_option maxHeartbeats 600000 in
/-- Complete-public-transcript lower bound for the actual affine binary model.
For prevalence, only informative sites with a nonzero budget require an
interior success probability at the center. -/
theorem FederatedProtocol.affineBernoulliRisk_lower
    {ε δ : ι → ℝ} (hP : P.IsPrivate ε δ)
    (hn : ∀ i, 0 < n i) (hε : ∀ i, 0 ≤ ε i) (hδ : ∀ i, 0 ≤ δ i)
    (a s : ι → ℝ) (θ₀ h ζ x : ℝ) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1 / 2)
    (hx : 0 ≤ x) (hxh : x ≤ h) (hxζ : x ≤ ζ)
    (hs : ∀ i, s i ∈ Set.Icc (0 : ℝ) 1)
    (ha : ∀ i, 0 < s i → (ε i ≠ 0 ∨ δ i ≠ 0) → a i ∈ Set.Icc ζ (1 - ζ))
    (hvalid : ∀ θ ∈ Set.Icc (θ₀ - h) (θ₀ + h), ∀ i,
      a i + s i * (θ - θ₀) ∈ Set.Icc (0 : ℝ) 1)
    (hprofile : federatedPrivacyProfile n ε δ s x ≤ 1)
    (readout : PublicSeed × (ℕ → ι × Message) → ℝ) (hr : Measurable readout) :
    let C := 128 / (ζ / 2) ^ 4
    ENNReal.ofReal (x ^ 2 / (256 * C ^ 2)) ≤
      ⨆ θ : Set.Icc (θ₀ - h) (θ₀ + h),
        P.readoutRisk (fun i => bernoulliSampleLaw (n i)
          (federatedAffineBernoulliParameter a s θ₀ θ.val i)) readout θ.val := by
  let h' := min h ζ
  let ν (θ : ℝ) (i : ι) := bernoulliSampleLaw (n i) (federatedAffineBernoulliParameter a s θ₀ θ i)
  let b (i : ι) := s i ^ 2 * federatedMultiplicativeWeight (n i) (ε i)
  let w (i : ι) := s i ^ 2 * federatedFisherWeight (n i) (δ i)
  let c (i : ι) := s i * federatedTransportWeight (n i) (δ i)
  let C := 128 / (ζ / 2) ^ 4
  have hC : 1 ≤ C := by
    apply (le_div_iff₀ (by positivity : 0 < (ζ / 2) ^ 4)).2
    have h0 : (ζ / 2) ^ 4 ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
    linarith
  have hb (i : ι) : 0 ≤ b i := by
    unfold b federatedMultiplicativeWeight
    exact mul_nonneg (sq_nonneg _) (mul_nonneg (by positivity)
      (le_min zero_le_one (by positivity)))
  have hw (i : ι) : 0 ≤ w i := by
    unfold w federatedFisherWeight
    exact mul_nonneg (sq_nonneg _) (mul_nonneg (by positivity)
      (le_min zero_le_one (mul_nonneg (hδ i) (Real.sqrt_nonneg _))))
  have hTV (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) h') :
      probabilityTV (P.outputLaw (ν (θ₀ - t / 2))) (P.outputLaw (ν (θ₀ + t / 2))) ≤
        ENNReal.ofReal (Real.sqrt (C * federatedRateProfile b w c t)) := by
    let p (i : ι) := federatedAffineBernoulliParameter a s θ₀ (θ₀ - t / 2) i
    let q (i : ι) := federatedAffineBernoulliParameter a s θ₀ (θ₀ + t / 2) i
    have hth : t ≤ h := ht.2.trans (min_le_left _ _)
    have htζ : t ≤ ζ := ht.2.trans (min_le_right _ _)
    have hp' (i : ι) : (p i).val = a i - s i * (t / 2) := by
      rw [federatedAffineBernoulliParameter_eq a s θ₀ _ i
        (hvalid _ ⟨by linarith [ht.1], by linarith [ht.1, hth]⟩ i)]
      ring
    have hq' (i : ι) : (q i).val = a i + s i * (t / 2) := by
      rw [federatedAffineBernoulliParameter_eq a s θ₀ _ i
        (hvalid _ ⟨by linarith [ht.1, hth], by linarith [ht.1]⟩ i)]
      ring
    have hInterior (i : ι) (hne : p i ≠ q i) (hbud : ε i ≠ 0 ∨ δ i ≠ 0) :
        (p i).val ∈ Set.Icc (ζ / 2) (1 - ζ / 2) ∧
          (q i).val ∈ Set.Icc (ζ / 2) (1 - ζ / 2) := by
      have hpos : 0 < s i := by
        apply lt_of_le_of_ne (hs i).1
        intro he
        apply hne
        apply Subtype.ext
        rw [hp', hq', ← he, zero_mul, sub_zero, add_zero]
      rw [hp', hq']
      exact federatedPrevalence_affine_internal a s (fun j => 0 < s j ∧ (ε j ≠ 0 ∨ δ j ≠ 0))
        hζ (fun j _ => hs j) (fun j hj => ha j hj.1 hj.2) ht.1 htζ i ⟨hpos, hbud⟩
    have hd (i : ι) : |(p i).val - (q i).val| = s i * t := by
      rw [hp', hq', show (a i - s i * (t / 2)) - (a i + s i * (t / 2)) = -(s i * t) by ring,
        abs_neg, abs_of_nonneg (mul_nonneg (hs i).1 ht.1)]
    have hcompare := P.outputLaw_bernoulli_probabilityTV hP hn hε hδ
      (show 0 < ζ / 2 by positivity) (show ζ / 2 ≤ 1 / 2 by linarith) p q hInterior
    dsimp only at hcompare
    simp_rw [hd] at hcompare
    apply hcompare.trans_eq
    congr 3
    unfold federatedRateProfile
    apply Finset.sum_congr rfl
    intro i _
    dsimp [b, w, c, federatedMultiplicativeWeight, federatedFisherWeight, federatedTransportWeight]
    ring_nf
  have hbase := P.intervalRisk_lower_of_profile ν b w c hb hw θ₀ h' x C hC hx
    (le_min hxh hxζ) hprofile hTV readout hr
  refine hbase.trans (iSup_le fun θ => ?_)
  have hh : h' ≤ h := min_le_left _ _
  refine le_iSup (fun z : Set.Icc (θ₀ - h) (θ₀ + h) => P.readoutRisk (ν z.val) readout z.val)
    ⟨θ.val, ⟨by linarith [θ.property.1], by linarith [θ.property.2]⟩⟩


/-- The affine Bernoulli lower bound at the capped profile
threshold. Under the prevalence model, `a` is the positive-test probability
at the center and `s` the nonnegative slope after relabeling. -/
theorem FederatedProtocol.affineBernoulliRisk_rate_lower
    {ε δ : ι → ℝ} (hP : P.IsPrivate ε δ)
    (hn : ∀ i, 0 < n i) (hε : ∀ i, 0 ≤ ε i) (hδ : ∀ i, 0 ≤ δ i)
    (a s : ι → ℝ) (θ₀ h ζ : ℝ) (hh : 0 < h) (hh1 : h ≤ 1)
    (hζ : 0 < ζ) (hζ1 : ζ ≤ 1 / 2)
    (hs : ∀ i, s i ∈ Set.Icc (0 : ℝ) 1)
    (ha : ∀ i, 0 < s i → (ε i ≠ 0 ∨ δ i ≠ 0) → a i ∈ Set.Icc ζ (1 - ζ))
    (hvalid : ∀ θ ∈ Set.Icc (θ₀ - h) (θ₀ + h), ∀ i,
      a i + s i * (θ - θ₀) ∈ Set.Icc (0 : ℝ) 1)
    (readout : PublicSeed × (ℕ → ι × Message) → ℝ) (hr : Measurable readout) :
    let b (i : ι) := s i ^ 2 * federatedMultiplicativeWeight (n i) (ε i)
    let w (i : ι) := s i ^ 2 * federatedFisherWeight (n i) (δ i)
    let c (i : ι) := s i * federatedTransportWeight (n i) (δ i)
    let R := federatedCappedRadius b w c h
    let C := 128 / (ζ / 2) ^ 4
    ENNReal.ofReal (ζ ^ 2 / (256 * C ^ 2) * R ^ 2) ≤
      ⨆ θ : Set.Icc (θ₀ - h) (θ₀ + h),
        P.readoutRisk (fun i => bernoulliSampleLaw (n i)
          (federatedAffineBernoulliParameter a s θ₀ θ.val i)) readout θ.val := by
  let b (i : ι) := s i ^ 2 * federatedMultiplicativeWeight (n i) (ε i)
  let w (i : ι) := s i ^ 2 * federatedFisherWeight (n i) (δ i)
  let c (i : ι) := s i * federatedTransportWeight (n i) (δ i)
  let C := 128 / (ζ / 2) ^ 4
  let R := federatedCappedRadius b w c h
  have hb (i : ι) : 0 ≤ b i := by
    unfold b federatedMultiplicativeWeight
    exact mul_nonneg (sq_nonneg _) (mul_nonneg (by positivity)
      (le_min zero_le_one (by positivity)))
  have hw (i : ι) : 0 ≤ w i := by
    unfold w federatedFisherWeight
    exact mul_nonneg (sq_nonneg _) (mul_nonneg (by positivity)
      (le_min zero_le_one (mul_nonneg (hδ i) (Real.sqrt_nonneg _))))
  have hc (i : ι) : 0 ≤ c i := by
    unfold c federatedTransportWeight
    exact mul_nonneg (hs i).1 (mul_nonneg (by positivity) (hδ i))
  obtain ⟨hx₀, hxh, hxζ, hprof⟩ := federatedCappedRadius_scaled b w c hb hw hc hh hh1 hζ (by linarith)
  have hlow := P.affineBernoulliRisk_lower hP hn hε hδ a s θ₀ h ζ (ζ * R) hζ hζ1
    hx₀ hxh hxζ hs ha hvalid hprof readout hr
  dsimp only at hlow ⊢
  simpa only [mul_pow, mul_div_right_comm, mul_comm (R ^ 2)] using hlow

end FormalDP
end
