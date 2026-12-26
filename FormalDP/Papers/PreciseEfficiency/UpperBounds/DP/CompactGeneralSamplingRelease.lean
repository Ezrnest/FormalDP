import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.CompactSamplingRelease

/-!
# General-model sampling releases from heterogeneous partitions

The sampling construction in `thm:compact-general-efficiency`.
A measurable pilot selects a
partition, local center and influence readout on the original record space.
The same two-stage estimator has the original privacy budget and an exact
three-term full iid risk, retaining zero true cell masses on every history.
Model-derived efficient readouts and uniform asymptotic risk are separate.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace FormalDP
variable {X S I : Type*} [MeasurableSpace X] [MeasurableSpace S]
  [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I] {d m : ℕ}

/-- A pilot-dependent partition influence channel on the original records. -/
def dpCompactPartitionInfluenceRelease
    (f : X → Option (Fin d)) (hf : Measurable f)
    (q : S → CategoricalParameter d) (hq : Measurable q)
    (T : S → CountChannelCentered (Option (Fin d)) →L[ℝ] E m) (hT : Measurable T)
    (κ η : ℝ) (n : ℕ) : Kernel (Dataset X n × S) (E m) :=
  (dpCompactMeasurableInfluenceRelease q hq T hT κ η n).comap
    (fun st => (fun i => f (st.1 i), st.2)) (by fun_prop)

instance dpCompactPartitionInfluenceRelease_isMarkov
    (f : X → Option (Fin d)) (hf : Measurable f)
    (q : S → CategoricalParameter d) (hq : Measurable q)
    (T : S → CountChannelCentered (Option (Fin d)) →L[ℝ] E m) (hT : Measurable T)
    (κ η : ℝ) (n : ℕ) : IsMarkovKernel (dpCompactPartitionInfluenceRelease f hf q hq T hT κ η n) := by
  unfold dpCompactPartitionInfluenceRelease
  infer_instance

theorem dpCompactPartitionInfluenceRelease_atHistory
    (f : X → Option (Fin d)) (hf : Measurable f)
    (q : S → CategoricalParameter d) (hq : Measurable q)
    (T : S → CountChannelCentered (Option (Fin d)) →L[ℝ] E m) (hT : Measurable T)
    (κ η : ℝ) (n : ℕ) (t : S) :
    mechanismAtHistory (dpCompactPartitionInfluenceRelease f hf q hq T hT κ η n) t =
      (mechanismAtHistory (dpCompactMeasurableInfluenceRelease q hq T hT κ η n) t).mapRecords f hf := rfl

theorem dpCompactPartitionInfluenceRelease_isApproxDP
    (f : X → Option (Fin d)) (hf : Measurable f)
    (q : S → CategoricalParameter d) (hq : Measurable q)
    (T : S → CountChannelCentered (Option (Fin d)) →L[ℝ] E m) (hT : Measurable T)
    {κ ε δ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (n : ℕ) (t : S) :
    IsApproxDP (mechanismAtHistory (dpCompactPartitionInfluenceRelease f hf q hq T hT κ
      (dpCalibratedEta κ ε δ) n) t) ε δ := by
  rw [dpCompactPartitionInfluenceRelease_atHistory]
  apply Mechanism.mapRecords_isApproxDP _ f hf hε hδ
  exact dpCompactMeasurableInfluenceRelease_isApproxDP q hq T hT hκ hκ1 hε hδ n t

/-- Exact risk uses the true cell law, including zero-mass cells; the pilot
only selects the center and readout. -/
theorem dpCompactPartitionInfluenceRelease_risk
    (f : X → Option (Fin d)) (hf : Measurable f)
    (q : S → CategoricalParameter d) (hq : Measurable q)
    (T : S → CountChannelCentered (Option (Fin d)) →L[ℝ] E m) (hT : Measurable T)
    (κ η c : ℝ) (n : ℕ) (P : Measure X) [IsProbabilityMeasure P]
    (r : ClosedCategoricalParameter d) (hr : P.map f = closedCategoricalLaw r) (t : S)
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W) (center a : E m) :
    let L := (T t).comp countStateCenteredLinearEmbedding
    mechanismRisk (mechanismAtHistory (dpCompactPartitionInfluenceRelease f hf q hq T hT κ η n) t)
        (iidLaw P n) (fun z => quadraticLoss W a (center + c • z)) =
      ENNReal.ofReal ((c * η) ^ 2 * (n : ℝ) *
          Matrix.trace (operatorMatrix m W * (rectangularOperatorMatrix L *
            categoricalCovariance r.val * (rectangularOperatorMatrix L).transpose)) +
        c ^ 2 * (linearProfileNoise (T t) κ).weightedSecondMoment W +
        ⟪a - center - (c * η * n) • L (r.val - (q t).val),
          W (a - center - (c * η * n) • L (r.val - (q t).val))⟫) := by
  dsimp only
  have hloss : Measurable (fun z => quadraticLoss W a (center + c • z)) :=
    (measurable_quadraticLoss W a).comp (measurable_const.fun_add ((measurable_const (a := c)).fun_smul measurable_id))
  rw [dpCompactPartitionInfluenceRelease_atHistory, mechanismRisk_iidOutputLaw _ _ _ hloss,
    iidOutputLaw, Mechanism.mapRecords_iidLaw, hr]
  rw [← iidOutputLaw, ← mechanismRisk_iidOutputLaw _ _ _ hloss]
  exact dpCompactMeasurableInfluenceRelease_risk_closed q hq T hT κ η c n r t W hW center a

/-- Heterogeneous partitions share one original-record kernel. The chart
selector and local readout extensions only need to be measurable. -/
def dpCompactPartitionInfluenceFamilyRelease (d : I → ℕ)
    (f : (i : I) → X → Option (Fin (d i))) (hf : ∀ i, Measurable (f i))
    (q : (i : I) → S → CategoricalParameter (d i)) (hq : ∀ i, Measurable (q i))
    (T : (i : I) → S → CountChannelCentered (Option (Fin (d i))) →L[ℝ] E m)
    (hT : ∀ i, Measurable (T i)) (j : S → I) (hj : Measurable j)
    (κ η : ℝ) (n : ℕ) : Kernel (Dataset X n × S) (E m) :=
  selectedKernel (fun i => dpCompactPartitionInfluenceRelease (f i) (hf i)
    (q i) (hq i) (T i) (hT i) κ η n) (fun st => j st.2) (hj.comp measurable_snd)

instance dpCompactPartitionInfluenceFamilyRelease_isMarkov (d : I → ℕ)
    (f : (i : I) → X → Option (Fin (d i))) (hf : ∀ i, Measurable (f i))
    (q : (i : I) → S → CategoricalParameter (d i)) (hq : ∀ i, Measurable (q i))
    (T : (i : I) → S → CountChannelCentered (Option (Fin (d i))) →L[ℝ] E m)
    (hT : ∀ i, Measurable (T i)) (j : S → I) (hj : Measurable j)
    (κ η : ℝ) (n : ℕ) : IsMarkovKernel
      (dpCompactPartitionInfluenceFamilyRelease d f hf q hq T hT j hj κ η n) := by
  unfold dpCompactPartitionInfluenceFamilyRelease
  infer_instance

theorem dpCompactPartitionInfluenceFamilyRelease_atHistory (d : I → ℕ)
    (f : (i : I) → X → Option (Fin (d i))) (hf : ∀ i, Measurable (f i))
    (q : (i : I) → S → CategoricalParameter (d i)) (hq : ∀ i, Measurable (q i))
    (T : (i : I) → S → CountChannelCentered (Option (Fin (d i))) →L[ℝ] E m)
    (hT : ∀ i, Measurable (T i)) (j : S → I) (hj : Measurable j)
    (κ η : ℝ) (n : ℕ) (t : S) :
    mechanismAtHistory (dpCompactPartitionInfluenceFamilyRelease d f hf q hq T hT j hj κ η n) t =
      mechanismAtHistory (dpCompactPartitionInfluenceRelease (f (j t)) (hf (j t))
        (q (j t)) (hq (j t)) (T (j t)) (hT (j t)) κ η n) t := by
  apply Mechanism.ext
  apply Kernel.ext
  intro x
  simp only [mechanismAtHistory, Kernel.comap_apply,
    dpCompactPartitionInfluenceFamilyRelease, selectedKernel_apply]

theorem dpCompactPartitionInfluenceFamilyRelease_isApproxDP (d : I → ℕ)
    (f : (i : I) → X → Option (Fin (d i))) (hf : ∀ i, Measurable (f i))
    (q : (i : I) → S → CategoricalParameter (d i)) (hq : ∀ i, Measurable (q i))
    (T : (i : I) → S → CountChannelCentered (Option (Fin (d i))) →L[ℝ] E m)
    (hT : ∀ i, Measurable (T i)) (j : S → I) (hj : Measurable j)
    {κ ε δ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (n : ℕ) (t : S) :
    IsApproxDP (mechanismAtHistory (dpCompactPartitionInfluenceFamilyRelease d f hf q hq T hT j hj κ
      (dpCalibratedEta κ ε δ) n) t) ε δ := by
  rw [dpCompactPartitionInfluenceFamilyRelease_atHistory]
  exact dpCompactPartitionInfluenceRelease_isApproxDP _ _ _ _ _ _ hκ hκ1 hε hδ n t

/-- The same original-record two-stage estimator, with physical affine readout. -/
def dpCompactGeneralSamplingEstimator {n₁ n₂ : ℕ}
    (M : Mechanism X S n₁) (d : I → ℕ)
    (f : (i : I) → X → Option (Fin (d i))) (hf : ∀ i, Measurable (f i))
    (q : (i : I) → S → CategoricalParameter (d i)) (hq : ∀ i, Measurable (q i))
    (T : (i : I) → S → CountChannelCentered (Option (Fin (d i))) →L[ℝ] E m)
    (hT : ∀ i, Measurable (T i)) (j : S → I) (hj : Measurable j)
    (κ η c : ℝ) (ψ : S → E m) (hψ : Measurable ψ) : EstimatorKernel X (n₁ + n₂) m :=
  (adaptiveBlockMechanism M
    (dpCompactPartitionInfluenceFamilyRelease d f hf q hq T hT j hj κ η n₂)).postprocess
    (fun tz => ψ tz.1 + c • tz.2) ((hψ.comp measurable_fst).fun_add ((measurable_const (a := c)).fun_smul measurable_snd))

theorem dpCompactGeneralSamplingEstimator_isApproxDP {n₁ n₂ : ℕ}
    (M : Mechanism X S n₁) (d : I → ℕ)
    (f : (i : I) → X → Option (Fin (d i))) (hf : ∀ i, Measurable (f i))
    (q : (i : I) → S → CategoricalParameter (d i)) (hq : ∀ i, Measurable (q i))
    (T : (i : I) → S → CountChannelCentered (Option (Fin (d i))) →L[ℝ] E m)
    (hT : ∀ i, Measurable (T i)) (j : S → I) (hj : Measurable j)
    (c : ℝ) (ψ : S → E m) (hψ : Measurable ψ)
    {κ ε δ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hM : IsApproxDP M ε δ) :
    IsApproxDP (dpCompactGeneralSamplingEstimator (n₂ := n₂) M d f hf q hq T hT j hj κ
      (dpCalibratedEta κ ε δ) c ψ hψ) ε δ := by
  unfold dpCompactGeneralSamplingEstimator
  apply IsApproxDP.postprocess
  apply isApproxDP_adaptiveBlockMechanism_sameBudget _ _ hM
  intro t
  exact dpCompactPartitionInfluenceFamilyRelease_isApproxDP d f hf q hq T hT j hj
    hκ hκ1 hε hδ n₂ t

/-- Exact full risk: true sampling covariance, actual noise energy, and
squared target bias, integrated over the same private pilot's output law.
All pilot histories and all true zero cell probabilities are retained. -/
theorem dpCompactGeneralSamplingEstimator_risk {n₁ n₂ : ℕ}
    (M : Mechanism X S n₁) (d : I → ℕ)
    (f : (i : I) → X → Option (Fin (d i))) (hf : ∀ i, Measurable (f i))
    (q : (i : I) → S → CategoricalParameter (d i)) (hq : ∀ i, Measurable (q i))
    (T : (i : I) → S → CountChannelCentered (Option (Fin (d i))) →L[ℝ] E m)
    (hT : ∀ i, Measurable (T i)) (j : S → I) (hj : Measurable j)
    (κ η c : ℝ) (ψ : S → E m) (hψ : Measurable ψ)
    (P : Measure X) [IsProbabilityMeasure P]
    (r : (i : I) → ClosedCategoricalParameter (d i)) (hr : ∀ i, P.map (f i) = closedCategoricalLaw (r i))
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W) (a : E m) :
    let L := fun t => (T (j t) t).comp countStateCenteredLinearEmbedding
    mechanismRisk (dpCompactGeneralSamplingEstimator (n₂ := n₂) M d f hf q hq T hT j hj κ η c ψ hψ)
        (iidLaw P (n₁ + n₂)) (quadraticLoss W a) =
      ∫⁻ t, ENNReal.ofReal ((c * η) ^ 2 * (n₂ : ℝ) *
          Matrix.trace (operatorMatrix m W * (rectangularOperatorMatrix (L t) *
            categoricalCovariance (r (j t)).val * (rectangularOperatorMatrix (L t)).transpose)) +
        c ^ 2 * (linearProfileNoise (T (j t) t) κ).weightedSecondMoment W +
        ⟪a - ψ t - (c * η * n₂) • L t ((r (j t)).val - (q (j t) t).val),
          W (a - ψ t - (c * η * n₂) • L t ((r (j t)).val - (q (j t) t).val))⟫)
        ∂iidOutputLaw M P := by
  dsimp only
  have hread : Measurable (fun tz : S × E m => ψ tz.1 + c • tz.2) :=
    (hψ.comp measurable_fst).fun_add ((measurable_const (a := c)).fun_smul measurable_snd)
  have hloss := measurable_quadraticLoss W a
  rw [mechanismRisk_iidOutputLaw _ _ _ hloss, dpCompactGeneralSamplingEstimator,
    iidOutputLaw_postprocess_lintegral _ _ _ hread _ hloss,
    adaptiveBlockMechanism_iid_lintegral M _ P
      (fun tz => quadraticLoss W a (ψ tz.1 + c • tz.2)) (hloss.comp hread)]
  apply lintegral_congr
  intro t
  have ht : Measurable (fun z => quadraticLoss W a (ψ t + c • z)) :=
    hloss.comp (measurable_const.fun_add ((measurable_const (a := c)).fun_smul measurable_id))
  rw [iidOutputLaw, Measure.lintegral_bind (mechanismAtHistory _ t).kernel.aemeasurable ht.aemeasurable]
  change mechanismRisk (mechanismAtHistory _ t) (iidLaw P n₂) _ = _
  rw [dpCompactPartitionInfluenceFamilyRelease_atHistory]
  exact dpCompactPartitionInfluenceRelease_risk _ _ _ _ _ _ κ η c n₂ P (r (j t)) (hr (j t)) t W hW (ψ t) a

/-- Physical-coordinate full risk under any original-record probability law.
The true cell laws are constructed internally, so zero-probability cells do
not require separate witnesses or exclusions. -/
theorem dpCompactGeneralSamplingEstimator_physical_risk {n₁ n₂ : ℕ}
    (M : Mechanism X S n₁) (d : I → ℕ)
    (f : (i : I) → X → Option (Fin (d i))) (hf : ∀ i, Measurable (f i))
    (q : (i : I) → S → CategoricalParameter (d i)) (hq : ∀ i, Measurable (q i))
    (T : (i : I) → S → CountChannelCentered (Option (Fin (d i))) →L[ℝ] E m)
    (hT : ∀ i, Measurable (T i)) (j : S → I) (hj : Measurable j)
    (κ η : ℝ) (hscale : (n₂ : ℝ) * η ≠ 0) (ψ : S → E m) (hψ : Measurable ψ)
    (P : ProbabilityMeasure X)
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W) (a : E m) :
    let r := fun i => closedCategoricalParameterOfLaw
      ((P.map (f i) : ProbabilityMeasure (Option (Fin (d i)))) : Measure (Option (Fin (d i))))
    let L := fun t => (T (j t) t).comp countStateCenteredLinearEmbedding
    mechanismRisk (dpCompactGeneralSamplingEstimator (n₂ := n₂) M d f hf q hq T hT j hj κ η ((n₂ : ℝ) * η)⁻¹ ψ hψ)
        (iidLaw (P : Measure X) (n₁ + n₂)) (quadraticLoss W a) =
      ∫⁻ t, ENNReal.ofReal ((n₂ : ℝ)⁻¹ *
          Matrix.trace (operatorMatrix m W * (rectangularOperatorMatrix (L t) *
            categoricalCovariance (r (j t)).val * (rectangularOperatorMatrix (L t)).transpose)) +
        (((n₂ : ℝ) * η)⁻¹) ^ 2 * (linearProfileNoise (T (j t) t) κ).weightedSecondMoment W +
        ⟪a - ψ t - L t ((r (j t)).val - (q (j t) t).val),
          W (a - ψ t - L t ((r (j t)).val - (q (j t) t).val))⟫)
        ∂iidOutputLaw M (P : Measure X) := by
  dsimp only
  let r := fun i => closedCategoricalParameterOfLaw
    ((P.map (f i) : ProbabilityMeasure (Option (Fin (d i)))) : Measure (Option (Fin (d i))))
  have hr (i : I) : (P : Measure X).map (f i) = closedCategoricalLaw (r i) :=
    (closedCategoricalLaw_parameterOfLaw
      (((P.map (f i) : ProbabilityMeasure (Option (Fin (d i)))) : Measure (Option (Fin (d i)))))).symm
  rw [dpCompactGeneralSamplingEstimator_risk M d f hf q hq T hT j hj κ η _ ψ hψ
    (P : Measure X) r hr W hW a]
  have hn : (n₂ : ℝ) ≠ 0 := (mul_ne_zero_iff.mp hscale).1
  have hη : η ≠ 0 := (mul_ne_zero_iff.mp hscale).2
  have hc : ((n₂ : ℝ) * η)⁻¹ * η * n₂ = 1 := by field_simp
  have hv : (((n₂ : ℝ) * η)⁻¹ * η) ^ 2 * n₂ = (n₂ : ℝ)⁻¹ := by field_simp
  simp only [hc, hv, one_smul, r]

end FormalDP
