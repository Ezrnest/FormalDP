import FormalDP.Papers.FiniteSample.BernoulliPairRelease
import FormalDP.PrivateStatistics.FederatedBernoulliComparison
import FormalDP.PrivateStatistics.FederatedRecordRestriction

/-! Sharp Hellinger distance for Bernoulli releases. -/

noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace FormalDP

open PublicTranscript

universe u

variable {ι : Type u} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] {n : ι → ℕ}

/-- The pair profile allows a separate probability difference at
each site. -/
def bernoulliPairProfile (n : ι → ℕ) (ε δ : ι → ℝ)
    (p q : ι → Icc (0:ℝ) 1) : ℝ :=
  ∑ i, bernoulliPairSiteProfile (n i) (ε i) (δ i) (p i) (q i)

/-- The complete public transcript of a single exchange.
Every site's private seed uses a fair branch coin independent across sites. -/
def bernoulliPairParallel [Nonempty ι] (n : ι → ℕ) (ε δ : ι → ℝ) :
    FederatedProtocol Unit (fun i => BernoulliPairSeed (n i))
      (fun _ => CentralScalarRecord) (ι → BernoulliPairMessage) n :=
  FederatedProtocol.parallel (Fintype.equivFin ι) (Classical.choice inferInstance)
    (fun _ => Sum.inl 0) (fun i => bernoulliPairSeed (n i) (δ i))
    (fun i => bernoulliPairRelease (n i) (ε i) (δ i))
    (fun i => bernoulliPairRelease_measurable (n i) (ε i) (δ i))

/-- The common protocol satisfies both budgets under the
complete record-level privacy definition. -/
theorem bernoulliPairParallel_private [Nonempty ι] (n : ι → ℕ) (ε δ : ι → ℝ)
    (hn : ∀ i, 0 < n i) (hε : ∀ i, 0 ≤ ε i) :
    (bernoulliPairParallel n ε δ).IsPrivate ε δ := by
  unfold bernoulliPairParallel
  apply FederatedProtocol.parallel_isPrivate
  intro i
  exact bernoulliPairRelease_private (n i) (hn i) (ε i) (δ i) (hε i)

/-- A single protocol attains the
universal capped lower comparison for every heterogeneous probability pair
simultaneously. The lower comparison extends to the full closed interval. -/
theorem bernoulliPairParallel_separates :
    ∃ c > (0:ℝ), ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
      [MeasurableSingletonClass ι] [Nonempty ι],
      ∀ (n : ι → ℕ) (ε δ : ι → ℝ), (∀ i, 0 < n i) → (∀ i, 0 ≤ ε i) →
      (∀ i, 0 ≤ δ i) → (∀ i, δ i ≤ 1) →
      ∀ p q : ι → Icc (0:ℝ) 1,
        c * min 1 (bernoulliPairProfile n ε δ p q) ≤
          squaredHellinger ((bernoulliPairParallel n ε δ).outputLaw
            (fun i => bernoulliPairSample (n i) (p i)))
            ((bernoulliPairParallel n ε δ).outputLaw (fun i => bernoulliPairSample (n i) (q i))) := by
  obtain ⟨c,hc,hc₁,hl⟩ := bernoulliPairLocalKernel_separates
  refine ⟨c/2, by positivity, ?_⟩
  intro ι _ _ _ _ _ n ε δ hn hε hδ hδ' p q
  let P := bernoulliPairParallel n ε δ
  let L (i : ι) := bernoulliPairSample (n i) (p i)
  let R (i : ι) := bernoulliPairSample (n i) (q i)
  let K (i : ι) := bernoulliPairLocalKernel (n i) (ε i) (δ i)
  let T := FederatedProtocol.parallelDecoder (Y := fun _ : ι => BernoulliPairMessage) (Fintype.equivFin ι)
  have hT : Measurable T := FederatedProtocol.measurable_parallelDecoder (Fintype.equivFin ι)
  have hP : (P.outputLaw L).map T = Measure.pi (fun i => (L i).bind (K i)) :=
    FederatedProtocol.parallel_outputLaw_map_decoder _ _ _ _ _ _ _
  have hQ : (P.outputLaw R).map T = Measure.pi (fun i => (R i).bind (K i)) :=
    FederatedProtocol.parallel_outputLaw_map_decoder _ _ _ _ _ _ _
  have hmap := squaredHellinger_map_le hT (P.outputLaw L) (P.outputLaw R)
  rw [hP, hQ] at hmap
  have hsum := min_one_sum_le_squaredHellinger_pi
    (fun i => (L i).bind (K i)) (fun i => (R i).bind (K i))
    (fun i => bernoulliPairSiteProfile (n i) (ε i) (δ i) (p i) (q i))
    (fun i => bernoulliPairSiteProfile_nonneg (n i) (ε i) (δ i) (hδ i) (p i) (q i))
    hc.le hc₁ (fun i => hl (n i) (hn i) (ε i) (δ i) (hε i) (hδ i) (hδ' i) (p i) (q i))
  exact hsum.trans hmap

variable {PublicSeed Message : Type*} [MeasurableSpace PublicSeed] [MeasurableSpace Message]
  {PrivateSeed : ι → Type*} [∀ i, MeasurableSpace (PrivateSeed i)]

/-- The upper bound for arbitrary protocols.
It bounds the full public transcript of every private protocol, including
all adaptive rounds, before taking a supremum over protocols. -/
theorem FederatedProtocol.outputLaw_bernoulliPair_hellingerSq_le
    (P : FederatedProtocol PublicSeed PrivateSeed (fun _ => CentralScalarRecord) Message n)
    {ε δ : ι → ℝ} (hP : P.IsPrivate ε δ) (hn : ∀ i, 0 < n i)
    (hε : ∀ i, 0 ≤ ε i) (hδ : ∀ i, 0 ≤ δ i)
    {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/2)
    (p q : ι → Icc (0:ℝ) 1)
    (hp : ∀ i, (p i).val ∈ Icc η (1-η)) (hq : ∀ i, (q i).val ∈ Icc η (1-η)) :
    squaredHellinger (P.outputLaw (fun i => bernoulliPairSample (n i) (p i)))
      (P.outputLaw (fun i => bernoulliPairSample (n i) (q i))) ≤
      max 2 (128 / η^4) * min 1 (bernoulliPairProfile n ε δ p q) := by
  let f (_ : ι) := bernoulliPairRecord
  let hf (_ : ι) : Measurable bernoulliPairRecord := measurable_of_finite _
  let R := P.comapRecords f hf
  have hR : R.IsPrivate ε δ :=
    P.comapRecords_private f hf hP (fun _ => bernoulliPairRecord_injective)
  let L (i : ι) := bernoulliSampleLaw (n i) (p i)
  let T (i : ι) := bernoulliSampleLaw (n i) (q i)
  have hL : R.outputLaw L = P.outputLaw (fun i => bernoulliPairSample (n i) (p i)) := by
    change (P.comapRecords f hf).outputLaw L = _
    rw [P.comapRecords_outputLaw f hf]
    congr 1
    funext i
    exact (bernoulliPairSample_eq_map (n i) (p i)).symm
  have hT : R.outputLaw T = P.outputLaw (fun i => bernoulliPairSample (n i) (q i)) := by
    change (P.comapRecords f hf).outputLaw T = _
    rw [P.comapRecords_outputLaw f hf]
    congr 1
    funext i
    exact (bernoulliPairSample_eq_map (n i) (q i)).symm
  rw [← hL, ← hT]
  let w := bernoulliPairProfile n ε δ p q
  have hw : 0 ≤ w := Finset.sum_nonneg (fun i _ =>
    bernoulliPairSiteProfile_nonneg (n i) (ε i) (δ i) (hδ i) (p i) (q i))
  have hmain := R.outputLaw_bernoulli_hellingerSq_le hR hn hε hδ hη hη' p q
    (fun i _ _ => ⟨hp i, hq i⟩)
  have hdom (V : (i : ι) → Measure (Dataset Bool (n i))) :
      R.outputLaw V ≪ R.finiteInputTranscriptReference :=
    R.outputLaw_absolutelyContinuous V R.transcriptKernel_ac_finiteInputTranscriptReference
  have h : squaredHellinger (R.outputLaw L) (R.outputLaw T) ≤ (128 / η^4) * w := by
    rw [squaredHellinger_eq (hdom L) (hdom T)]
    exact hmain
  change squaredHellinger (R.outputLaw L) (R.outputLaw T) ≤ _ * min 1 w
  by_cases h' : w ≤ 1
  · rw [min_eq_right h']
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hw)
  · rw [min_eq_left (le_of_not_ge h'), mul_one]
    exact (squaredHellinger_le_two _ _).trans (le_max_left _ _)

end FormalDP
