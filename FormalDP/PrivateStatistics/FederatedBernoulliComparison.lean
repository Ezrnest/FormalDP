import FormalDP.PrivateStatistics.FederatedMidpoint
import FormalDP.PrivateStatistics.FederatedSiteComparison

/-! Sitewise comparison of the actual Bernoulli federated transcript laws. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace FormalDP
namespace FederatedProtocol

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
  [MeasurableSingletonClass ι]
  {PublicSeed Message : Type*} [MeasurableSpace PublicSeed] [MeasurableSpace Message]
  {PrivateSeed : ι → Type*} [∀ i, MeasurableSpace (PrivateSeed i)] {n : ι → ℕ}
  (P : FederatedProtocol PublicSeed PrivateSeed (fun _ => Bool) Message n)

private theorem affinity_self_of_probability {Y : Type*} [MeasurableSpace Y]
    {μ Q : Measure Y} [IsFiniteMeasure μ] [IsProbabilityMeasure Q] (hQ : Q ≪ μ) :
    PublicTranscript.transcriptAffinity μ Q Q = 1 := by
  unfold PublicTranscript.transcriptAffinity
  simp_rw [Real.sqrt_mul_self ENNReal.toReal_nonneg]
  simpa using Measure.integral_toReal_rnDeriv hQ

private theorem outputLaw_site_eq_of_zero_budgets
    (ν : (i : ι) → Measure (Dataset Bool (n i))) [∀ i, IsProbabilityMeasure (ν i)]
    {ε δ : ι → ℝ} (hP : P.IsPrivate ε δ) (i : ι)
    (hε : ε i = 0) (hδ : δ i = 0)
    (L R : Measure (Dataset Bool (n i))) [IsProbabilityMeasure L] [IsProbabilityMeasure R] :
    P.outputLaw (Function.update ν i L) = P.outputLaw (Function.update ν i R) := by
  let M := P.averagedSiteMechanism ν i
  have hM : IsApproxDP M 0 0 := by
    simpa only [hε, hδ] using P.averagedSiteMechanism_private ν hP i
  let T : Dataset Bool (n i) := fun _ => false
  have hfixed (S : Dataset Bool (n i)) : M.kernel S = M.kernel T := by
    ext E hE
    have ha := IsApproxDP.dataset_chain_bound_zero_epsilon M hM le_rfl S T E hE
    have hb := IsApproxDP.dataset_chain_bound_zero_epsilon M hM le_rfl T S E hE
    simp only [approxDPDefect, ENNReal.ofReal_zero, zero_mul, add_zero] at ha hb
    exact ha.antisymm hb
  rw [← P.averagedSiteMechanism_output ν i L, ← P.averagedSiteMechanism_output ν i R]
  change L.bind M.kernel = R.bind M.kernel
  ext E hE
  rw [Measure.bind_apply hE (Kernel.aemeasurable _), Measure.bind_apply hE (Kernel.aemeasurable _)]
  simp only [hfixed, lintegral_const, measure_univ, mul_one]

/-- Transcript comparison for arbitrary heterogeneous Bernoulli endpoint
families. The squared Hellinger distance is bounded by the sum of mixed site budgets. -/
theorem outputLaw_bernoulli_hellingerSq_le
    {ε δ : ι → ℝ} (hP : P.IsPrivate ε δ)
    (hn : ∀ i, 0 < n i) (hε : ∀ i, 0 ≤ ε i) (hδ : ∀ i, 0 ≤ δ i)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2)
    (p q : ι → Icc (0 : ℝ) 1)
    (hInterior : ∀ i, p i ≠ q i → (ε i ≠ 0 ∨ δ i ≠ 0) →
      (p i).val ∈ Icc η (1 - η) ∧ (q i).val ∈ Icc η (1 - η)) :
    let L (i : ι) := bernoulliSampleLaw (n i) (p i)
    let R (i : ι) := bernoulliSampleLaw (n i) (q i)
    let t (i : ι) := |(p i).val - (q i).val|
    let b (i : ι) := (n i : ℝ) * min 1 ((n i : ℝ) * (Real.exp (ε i) - 1)^2)
    let ω (i : ι) := (n i : ℝ) * min 1 (δ i * Real.sqrt (n i))
    let a (i : ι) := (n i : ℝ) * δ i
    2 - 2 * PublicTranscript.transcriptAffinity P.finiteInputTranscriptReference
      (P.outputLaw L) (P.outputLaw R) ≤
      (128 / η^4) * ∑ i, (b i * (t i)^2 + min (ω i * (t i)^2) (a i * t i)) := by
  let L (i : ι) := bernoulliSampleLaw (n i) (p i)
  let R (i : ι) := bernoulliSampleLaw (n i) (q i)
  let A (i : ι) := PublicTranscript.midpointMeasure (L i) (R i)
  let B := P.finiteInputTranscriptReference
  let t (i : ι) := |(p i).val - (q i).val|
  let b (i : ι) := (n i : ℝ) * min 1 ((n i : ℝ) * (Real.exp (ε i) - 1)^2)
  let ω (i : ι) := (n i : ℝ) * min 1 (δ i * Real.sqrt (n i))
  let a (i : ι) := (n i : ℝ) * δ i
  let u (i : ι) := b i * (t i)^2 + min (ω i * (t i)^2) (a i * t i)
  let C := 128 / η^4
  letI (i : ι) : IsProbabilityMeasure (A i) := by unfold A; infer_instance
  letI (i j : ι) : IsProbabilityMeasure ((Function.update A i (L i)) j) := by
    by_cases hij : j = i
    · subst j
      rw [Function.update_self]
      exact bernoulliSampleLaw_isProbability (n i) (p i)
    · simp only [Function.update_of_ne hij]
      infer_instance
  letI (i j : ι) : IsProbabilityMeasure ((Function.update A i (R i)) j) := by
    by_cases hij : j = i
    · subst j
      rw [Function.update_self]
      exact bernoulliSampleLaw_isProbability (n i) (q i)
    · simp only [Function.update_of_ne hij]
      infer_instance
  have hdom (ν : (i : ι) → Measure (Dataset Bool (n i))) : P.outputLaw ν ≪ B :=
    P.outputLaw_absolutelyContinuous ν P.transcriptKernel_ac_finiteInputTranscriptReference
  have hLR : P.outputLaw L ≪ P.outputLaw A ∧ P.outputLaw R ≪ P.outputLaw A := by
    obtain ⟨hl, hr⟩ := PublicTranscript.finite_pi_midpoint_withDensity L R
    exact ⟨((hl.symm).absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)).comp_right _,
      ((hr.symm).absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)).comp_right _⟩
  have hsiteRef (i : ι) :
      P.outputLaw (Function.update A i (L i)) ≪ P.outputLaw A ∧
        P.outputLaw (Function.update A i (R i)) ≪ P.outputLaw A := by
    obtain ⟨hl, hr⟩ := PublicTranscript.finite_pi_midpoint_withDensity_site L R i
    exact ⟨((hl.symm).absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)).comp_right _,
      ((hr.symm).absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)).comp_right _⟩
  have hAff :
      PublicTranscript.transcriptAffinity (P.outputLaw A) (P.outputLaw L) (P.outputLaw R) =
        PublicTranscript.transcriptAffinity B (P.outputLaw L) (P.outputLaw R) :=
    PublicTranscript.transcriptAffinity_reference_eq hLR.1 hLR.2 (hdom L) (hdom R)
  have hAffSite (i : ι) :
      PublicTranscript.transcriptAffinity (P.outputLaw A)
        (P.outputLaw (Function.update A i (L i))) (P.outputLaw (Function.update A i (R i))) =
      PublicTranscript.transcriptAffinity B
        (P.outputLaw (Function.update A i (L i))) (P.outputLaw (Function.update A i (R i))) :=
    PublicTranscript.transcriptAffinity_reference_eq (hsiteRef i).1 (hsiteRef i).2 (hdom _) (hdom _)
  have hsite (i : ι) :
      2 - 2 * PublicTranscript.transcriptAffinity B
        (P.outputLaw (Function.update A i (L i))) (P.outputLaw (Function.update A i (R i))) ≤
        C * u i := by
    by_cases hi : p i = q i
    · have he : R i = L i := by simp [L, R, hi]
      rw [he, affinity_self_of_probability (hdom _)]
      simp [u, t, hi]
    · by_cases hactive : ε i ≠ 0 ∨ δ i ≠ 0
      · exact P.outputLaw_site_hellinger A hP i (hn i) (hε i) (hδ i) hη hη1
          (p i) (q i) (hInterior i hi hactive).1 (hInterior i hi hactive).2
          P.transcriptKernel_ac_finiteInputTranscriptReference
      · have hz : ε i = 0 ∧ δ i = 0 := by simpa only [not_or, not_not] using hactive
        have hsame := outputLaw_site_eq_of_zero_budgets P A hP i hz.1 hz.2 (L i) (R i)
        rw [hsame, affinity_self_of_probability (hdom _)]
        simp [u, b, ω, a, hz.1, hz.2]
  have hCombined :
      1 - PublicTranscript.transcriptAffinity B (P.outputLaw L) (P.outputLaw R) ≤
        ∑ i, (1 - PublicTranscript.transcriptAffinity B
          (P.outputLaw (Function.update A i (L i))) (P.outputLaw (Function.update A i (R i)))) := by
    have hComparison := P.outputLaw_affinity_product_midpoint L R
    dsimp only at hComparison
    change 1 - PublicTranscript.transcriptAffinity (P.outputLaw A) (P.outputLaw L) (P.outputLaw R) ≤
        ∑ i, (1 - PublicTranscript.transcriptAffinity (P.outputLaw A)
          (P.outputLaw (Function.update A i (L i))) (P.outputLaw (Function.update A i (R i)))) at hComparison
    simpa only [hAff, hAffSite] using hComparison
  calc
    _ ≤ 2 * ∑ i, (1 - PublicTranscript.transcriptAffinity B
        (P.outputLaw (Function.update A i (L i))) (P.outputLaw (Function.update A i (R i)))) := by
      linarith
    _ = ∑ i, (2 - 2 * PublicTranscript.transcriptAffinity B
        (P.outputLaw (Function.update A i (L i))) (P.outputLaw (Function.update A i (R i)))) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ i, C * u i := Finset.sum_le_sum fun i _ => hsite i
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- Transcript comparison for arbitrary heterogeneous Bernoulli endpoint
families. The mixed sitewise budget is summed before taking a square root. -/
theorem outputLaw_bernoulli_probabilityTV
    {ε δ : ι → ℝ} (hP : P.IsPrivate ε δ)
    (hn : ∀ i, 0 < n i) (hε : ∀ i, 0 ≤ ε i) (hδ : ∀ i, 0 ≤ δ i)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2)
    (p q : ι → Icc (0 : ℝ) 1)
    (hInterior : ∀ i, p i ≠ q i → (ε i ≠ 0 ∨ δ i ≠ 0) →
      (p i).val ∈ Icc η (1 - η) ∧ (q i).val ∈ Icc η (1 - η)) :
    let L (i : ι) := bernoulliSampleLaw (n i) (p i)
    let R (i : ι) := bernoulliSampleLaw (n i) (q i)
    let t (i : ι) := |(p i).val - (q i).val|
    let b (i : ι) := (n i : ℝ) * min 1 ((n i : ℝ) * (Real.exp (ε i) - 1)^2)
    let ω (i : ι) := (n i : ℝ) * min 1 (δ i * Real.sqrt (n i))
    let a (i : ι) := (n i : ℝ) * δ i
    probabilityTV (P.outputLaw L) (P.outputLaw R) ≤
      ENNReal.ofReal (Real.sqrt ((128 / η^4) *
        ∑ i, (b i * (t i)^2 + min (ω i * (t i)^2) (a i * t i)))) := by
  dsimp only
  let L (i : ι) := bernoulliSampleLaw (n i) (p i)
  let R (i : ι) := bernoulliSampleLaw (n i) (q i)
  have hdom (ν : (i : ι) → Measure (Dataset Bool (n i))) :
      P.outputLaw ν ≪ P.finiteInputTranscriptReference :=
    P.outputLaw_absolutelyContinuous ν P.transcriptKernel_ac_finiteInputTranscriptReference
  rw [← ENNReal.ofReal_toReal
    ((probabilityTV_le_one (P.outputLaw L) (P.outputLaw R)).trans_lt ENNReal.one_lt_top).ne]
  apply ENNReal.ofReal_le_ofReal
  exact (PublicTranscript.probabilityTV_le_hellinger (hdom L) (hdom R)).trans
    (Real.sqrt_le_sqrt (P.outputLaw_bernoulli_hellingerSq_le hP hn hε hδ hη hη1 p q hInterior))

end FederatedProtocol
end FormalDP
