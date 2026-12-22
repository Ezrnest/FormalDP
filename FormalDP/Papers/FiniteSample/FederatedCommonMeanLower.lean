import FormalDP.Papers.FiniteSample.FederatedPrevalenceLower
import FormalDP.Papers.FiniteSample.CentralScalar
import FormalDP.PrivateStatistics.FederatedRecordRestriction

/-! Reduction of the bounded common-mean lower bound to actual sign laws. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- Each record has the same mean, while the independent marginal laws
can vary across sites and across records within a site. -/
structure FederatedCommonMeanPopulation (n : ι → ℕ) (h : ℝ) where
  mean : ℝ
  mean_mem : mean ∈ Set.Icc (-h) h
  marginal : (i : ι) → Fin (n i) → ProbabilityMeasure CentralScalarRecord
  marginal_mean : ∀ i j, (∫ x, x.val ∂(marginal i j : Measure CentralScalarRecord)) = mean

/-- The independent ordered sample law within each site of the common-mean population. -/
def FederatedCommonMeanPopulation.siteLaw {n : ι → ℕ} {h : ℝ}
    (V : FederatedCommonMeanPopulation n h) (i : ι) :
    Measure (Dataset CentralScalarRecord (n i)) :=
  Measure.pi fun j => (V.marginal i j : Measure CentralScalarRecord)

instance {n : ι → ℕ} {h : ℝ} (V : FederatedCommonMeanPopulation n h) (i : ι) :
    IsProbabilityMeasure (V.siteLaw i) := by
  unfold FederatedCommonMeanPopulation.siteLaw
  infer_instance

private def commonMeanSign (b : Bool) : CentralScalarRecord :=
  if b then ⟨1, by norm_num, by norm_num⟩ else ⟨-1, by norm_num, by norm_num⟩

private theorem commonMeanSign_injective : Function.Injective commonMeanSign := by
  intro b c h
  cases b <;> cases c <;> simp_all [commonMeanSign] <;> norm_num at h

private def signCommonMeanPopulation (n : ι → ℕ) {h : ℝ} (hh : h ≤ 1)
    (θ : Set.Icc (0 - h) (0 + h)) : FederatedCommonMeanPopulation n h where
  mean := θ.val
  mean_mem := by simpa using θ.property
  marginal := fun i _ => ⟨bernoulliMeasure (commonMeanSign true) (commonMeanSign false)
    (federatedAffineBernoulliParameter (fun _ : ι => 1 / 2) (fun _ => 1 / 2) 0 θ.val i), inferInstance⟩
  marginal_mean := by
    intro i j
    change (∫ x, x.val ∂bernoulliMeasure (commonMeanSign true) (commonMeanSign false)
      (federatedAffineBernoulliParameter (fun _ : ι => 1 / 2) (fun _ => 1 / 2) 0 θ.val i)) = θ.val
    rw [integral_bernoulliMeasure, federatedAffineBernoulliParameter_eq]
    · simp [commonMeanSign]
      ring
    · obtain ⟨hl, hu⟩ := θ.property
      exact ⟨by linarith, by linarith⟩

variable {PublicSeed Message : Type*} [MeasurableSpace PublicSeed] [MeasurableSpace Message]
  {PrivateSeed : ι → Type*} [∀ i, MeasurableSpace (PrivateSeed i)] {n : ι → ℕ}
  (P : FederatedProtocol PublicSeed PrivateSeed (fun _ : ι => CentralScalarRecord) Message n)

set_option maxHeartbeats 650000 in
/-- The heterogeneous common-mean lower bound for every private full
public transcript and every measurable readout on the bounded record cube. -/
theorem FederatedProtocol.commonMeanRisk_rate_lower
    {ε δ : ι → ℝ} (hP : P.IsPrivate ε δ)
    (hn : ∀ i, 0 < n i) (hε : ∀ i, 0 ≤ ε i) (hδ : ∀ i, 0 ≤ δ i)
    (h : ℝ) (hh : 0 < h) (hh1 : h ≤ 1)
    (readout : PublicSeed × (ℕ → ι × Message) → ℝ) (hr : Measurable readout) :
    let b (i : ι) := federatedMultiplicativeWeight (n i) (ε i)
    let w (i : ι) := federatedFisherWeight (n i) (δ i)
    let c (i : ι) := federatedTransportWeight (n i) (δ i)
    let R := federatedCappedRadius b w c h
    let C := 128 / ((1 / 8 : ℝ) ^ 4)
    ENNReal.ofReal (R ^ 2 / (4096 * C ^ 2)) ≤
      ⨆ V : FederatedCommonMeanPopulation n h, P.readoutRisk V.siteLaw readout V.mean := by
  let b (i : ι) := federatedMultiplicativeWeight (n i) (ε i)
  let w (i : ι) := federatedFisherWeight (n i) (δ i)
  let c (i : ι) := federatedTransportWeight (n i) (δ i)
  let R := federatedCappedRadius b w c h
  let x := (1 / 4 : ℝ) * R
  let p (θ : ℝ) (i : ι) :=
    federatedAffineBernoulliParameter (fun _ : ι => 1 / 2) (fun _ => 1 / 2) 0 θ i
  have hb (i : ι) : 0 ≤ b i := by
    unfold b federatedMultiplicativeWeight
    exact mul_nonneg (by positivity) (le_min zero_le_one (by positivity))
  have hw (i : ι) : 0 ≤ w i := by
    unfold w federatedFisherWeight
    exact mul_nonneg (by positivity) (le_min zero_le_one (mul_nonneg (hδ i) (Real.sqrt_nonneg _)))
  have hc (i : ι) : 0 ≤ c i := mul_nonneg (by positivity) (hδ i)
  obtain ⟨hx, hxh, hxζ, hprof⟩ := federatedCappedRadius_scaled b w c hb hw hc hh hh1
    (show (0 : ℝ) < 1 / 4 by norm_num) (by norm_num)
  have hscaled : federatedPrivacyProfile n ε δ (fun _ => 1 / 2) x ≤ 1 := by
    apply le_trans _ hprof
    unfold federatedPrivacyProfile federatedRateProfile
    apply Finset.sum_le_sum
    intro i _
    have hb' : (1 / 2 : ℝ) ^ 2 * b i ≤ b i := mul_le_of_le_one_left (hb i) (by norm_num)
    have hw' : (1 / 2 : ℝ) ^ 2 * w i ≤ w i := mul_le_of_le_one_left (hw i) (by norm_num)
    have hc' : (1 / 2 : ℝ) * c i ≤ c i := mul_le_of_le_one_left (hc i) (by norm_num)
    exact add_le_add (mul_le_mul_of_nonneg_right hb' (sq_nonneg _))
      (min_le_min (mul_le_mul_of_nonneg_right hw' (sq_nonneg _)) (mul_le_mul_of_nonneg_right hc' hx))
  let f (_ : ι) := commonMeanSign
  have hf (i : ι) : Measurable (f i) := measurable_of_finite _
  let Q := P.comapRecords f hf
  have hQ : Q.IsPrivate ε δ := P.comapRecords_private f hf hP (fun _ => commonMeanSign_injective)
  have hvalid (θ : ℝ) (hθ : θ ∈ Set.Icc (0 - h) (0 + h)) (_ : ι) :
      (1 / 2 : ℝ) + (1 / 2) * (θ - 0) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hLower := Q.affineBernoulliRisk_lower hQ hn hε hδ (fun _ => 1 / 2) (fun _ => 1 / 2)
    0 h (1 / 4) x (by norm_num) (by norm_num) hx hxh hxζ
    (fun _ => by constructor <;> norm_num) (fun _ _ _ => by constructor <;> norm_num)
    hvalid hscaled readout hr
  dsimp only at hLower ⊢
  have he : (1 / 4 : ℝ) / 2 = 1 / 8 := by norm_num
  rw [he] at hLower
  have he' : R ^ 2 / (4096 * (128 / ((1 / 8 : ℝ) ^ 4)) ^ 2) =
      x ^ 2 / (256 * (128 / ((1 / 8 : ℝ) ^ 4)) ^ 2) := by
    dsimp [x]
    ring
  change ENNReal.ofReal (R ^ 2 / (4096 * (128 / ((1 / 8 : ℝ) ^ 4)) ^ 2)) ≤ _
  rw [he']
  refine hLower.trans (iSup_le fun θ => ?_)
  let V := signCommonMeanPopulation n hh1 θ
  refine le_trans ?_ (le_iSup
    (fun V : FederatedCommonMeanPopulation n h => P.readoutRisk V.siteLaw readout V.mean) V)
  change Q.readoutRisk (fun i => bernoulliSampleLaw (n i) (p θ.val i)) readout θ.val ≤
    P.readoutRisk V.siteLaw readout θ.val
  unfold FederatedProtocol.readoutRisk
  change (∫⁻ g, metricSquaredLoss θ.val (readout g) ∂(P.comapRecords f hf).outputLaw _) ≤ _
  rw [P.comapRecords_outputLaw f hf]
  have hV : (fun i => (bernoulliSampleLaw (n i) (p θ.val i)).map
      (fun S j => f i (S j))) = V.siteLaw := by
    funext i
    change ((iidLaw (bernoulliMeasure true false (p θ.val i)) (n i)).map
      (fun S j => f i (S j))) = _
    rw [iidLaw_map _ _ _ (hf i), map_bernoulliMeasure' _ _ (hf i)]
    rfl
  rw [hV]

end FormalDP
end
