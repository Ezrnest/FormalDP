import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.CompactRisk

/-!
# Random-center releases from heterogeneous finite partitions

The construction used in `thm:compact-general-efficiency`.
A pilot selects a finite partition
whose dimension may vary with the chart. Each branch acts on the original
records, adds independent Gaussian completion, and uses the chart profile.
The affine readout, original-budget privacy, exact full iid risk, and
fourth-moment localization bound refer to this same mechanism.

True cell laws may have zero masses on bad pilot histories. Only the positive
center is totalized; local model identities and uniform asymptotic chart
bounds are separate obligations.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology
namespace FormalDP

/-- A locally continuous center can be made globally measurable without
changing it on its chart. This does not alter the true observation law. -/
theorem dpCompact_measurable_partition_centers {T I : Type*} [TopologicalSpace T]
    [MeasurableSpace T] [BorelSpace T] (d : I → ℕ)
    (V : I → Set T) (hV : ∀ i, MeasurableSet (V i))
    (q : (i : I) → T → CategoricalParameter (d i)) (hq : ∀ i, ContinuousOn (q i) (V i))
    (q₀ : (i : I) → CategoricalParameter (d i)) :
    ∃ r : (i : I) → T → CategoricalParameter (d i),
      (∀ i, Measurable (r i)) ∧ (∀ i t, t ∈ V i → r i t = q i t) := by
  classical
  refine ⟨fun i => (V i).piecewise (q i) (fun _ => q₀ i), ?_, ?_⟩
  · intro i
    exact (hq i).measurable_piecewise continuousOn_const (hV i)
  · intro i t ht
    exact piecewise_eq_of_mem (V i) (q i) (fun _ => q₀ i) ht

variable {X T I : Type*} [MeasurableSpace X] [MeasurableSpace T]
  [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I] {d m : ℕ} {κ : ℝ}

/-- Conditional partition counts and Gaussian completion on the original records. -/
def dpCompactPartitionGaussianRelease
    (f : X → Option (Fin d)) (hf : Measurable f)
    (q : T → CategoricalParameter d) (hq : Measurable q)
    (L : ProfileKernel κ (CountChannelCentered (Option (Fin d))) (E m))
    (v : ℝ) (hv : 0 ≤ v) (η : ℝ) (n : ℕ) : Kernel (Dataset X n × T) (E m) :=
  (dpCompactGaussianCountRelease q hq (fun _ : Unit => L) (fun _ => ()) measurable_const
    v hv η n).comap (fun st => (fun i => f (st.1 i), st.2)) (by fun_prop)

instance dpCompactPartitionGaussianRelease_isMarkov
    (f : X → Option (Fin d)) (hf : Measurable f)
    (q : T → CategoricalParameter d) (hq : Measurable q)
    (L : ProfileKernel κ (CountChannelCentered (Option (Fin d))) (E m))
    (v : ℝ) (hv : 0 ≤ v) (η : ℝ) (n : ℕ) :
    IsMarkovKernel (dpCompactPartitionGaussianRelease f hf q hq L v hv η n) := by
  unfold dpCompactPartitionGaussianRelease
  infer_instance

theorem dpCompactPartitionGaussianRelease_atHistory
    (f : X → Option (Fin d)) (hf : Measurable f)
    (q : T → CategoricalParameter d) (hq : Measurable q)
    (L : ProfileKernel κ (CountChannelCentered (Option (Fin d))) (E m))
    (v : ℝ) (hv : 0 ≤ v) (η : ℝ) (n : ℕ) (t : T) :
    mechanismAtHistory (dpCompactPartitionGaussianRelease f hf q hq L v hv η n) t =
      (mechanismAtHistory (dpCompactGaussianCountRelease q hq (fun _ : Unit => L)
        (fun _ => ()) measurable_const v hv η n) t).mapRecords f hf := rfl

theorem dpCompactPartitionGaussianRelease_isApproxDP
    (f : X → Option (Fin d)) (hf : Measurable f)
    (q : T → CategoricalParameter d) (hq : Measurable q)
    (L : ProfileKernel κ (CountChannelCentered (Option (Fin d))) (E m))
    (v : ℝ) (hv : 0 ≤ v) {ε δ : ℝ}
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (n : ℕ) (t : T) :
    IsApproxDP (mechanismAtHistory (dpCompactPartitionGaussianRelease f hf q hq L v hv
      (dpCalibratedEta κ ε δ) n) t) ε δ := by
  rw [dpCompactPartitionGaussianRelease_atHistory]
  apply Mechanism.mapRecords_isApproxDP _ f hf hε hδ
  exact dpCompactCountRelease_isApproxDP q hq (fun _ : Unit => L) (fun _ => ()) measurable_const
    _ hκ hκ1 hε hδ n t

theorem dpCompactPartitionGaussianRelease_mechanismRisk
    (f : X → Option (Fin d)) (hf : Measurable f)
    (q : T → CategoricalParameter d) (hq : Measurable q)
    (L : ProfileKernel κ (CountChannelCentered (Option (Fin d))) (E m))
    (a lam : ℝ) (hv : 0 ≤ (1 - a) * lam) (η : ℝ) (n : ℕ)
    (P : ProbabilityMeasure X) (t : T) (loss : E m → ℝ≥0∞) (hloss : Measurable loss) :
    mechanismRisk (mechanismAtHistory (dpCompactPartitionGaussianRelease f hf q hq L
        ((1 - a) * lam) hv η n) t) (iidLaw (P : Measure X) n) loss =
      profileRisk L (countChannelCompletedLaw (P.map hf.aemeasurable) (q t) η n a lam) loss := by
  rw [dpCompactPartitionGaussianRelease_atHistory,
    mechanismRisk_iidOutputLaw _ _ _ hloss, iidOutputLaw, Mechanism.mapRecords_iidLaw]
  have hi := dpCompactGaussianCountRelease_iidLaw_of_probability q hq (fun _ : Unit => L)
    (fun _ => ()) measurable_const a lam hv η n (P.map hf.aemeasurable) t
  change (∫⁻ z, loss z ∂(iidLaw ((P.map hf.aemeasurable : ProbabilityMeasure (Option (Fin d))) : Measure _) n).bind
    (mechanismAtHistory (dpCompactGaussianCountRelease q hq (fun _ : Unit => L)
      (fun _ => ()) measurable_const ((1 - a) * lam) hv η n) t).kernel) = _
  rw [hi, ← profileRisk_eq_bind L _ _ hloss]

/-- All branches share the original record and output spaces; their internal
count dimensions may differ. -/
def dpCompactPartitionFamilyRelease (d : I → ℕ)
    (f : (i : I) → X → Option (Fin (d i))) (hf : ∀ i, Measurable (f i))
    (q : (i : I) → T → CategoricalParameter (d i)) (hq : ∀ i, Measurable (q i))
    (L : (i : I) → ProfileKernel κ (CountChannelCentered (Option (Fin (d i)))) (E m))
    (j : T → I) (hj : Measurable j) (v : ℝ) (hv : 0 ≤ v) (η : ℝ) (n : ℕ) :
    Kernel (Dataset X n × T) (E m) :=
  selectedKernel (fun i => dpCompactPartitionGaussianRelease (f i) (hf i) (q i) (hq i) (L i)
    v hv η n) (fun st => j st.2) (hj.comp measurable_snd)

instance dpCompactPartitionFamilyRelease_isMarkov (d : I → ℕ)
    (f : (i : I) → X → Option (Fin (d i))) (hf : ∀ i, Measurable (f i))
    (q : (i : I) → T → CategoricalParameter (d i)) (hq : ∀ i, Measurable (q i))
    (L : (i : I) → ProfileKernel κ (CountChannelCentered (Option (Fin (d i)))) (E m))
    (j : T → I) (hj : Measurable j) (v : ℝ) (hv : 0 ≤ v) (η : ℝ) (n : ℕ) :
    IsMarkovKernel (dpCompactPartitionFamilyRelease d f hf q hq L j hj v hv η n) := by
  unfold dpCompactPartitionFamilyRelease
  infer_instance

theorem dpCompactPartitionFamilyRelease_atHistory (d : I → ℕ)
    (f : (i : I) → X → Option (Fin (d i))) (hf : ∀ i, Measurable (f i))
    (q : (i : I) → T → CategoricalParameter (d i)) (hq : ∀ i, Measurable (q i))
    (L : (i : I) → ProfileKernel κ (CountChannelCentered (Option (Fin (d i)))) (E m))
    (j : T → I) (hj : Measurable j) (v : ℝ) (hv : 0 ≤ v) (η : ℝ) (n : ℕ) (t : T) :
    mechanismAtHistory (dpCompactPartitionFamilyRelease d f hf q hq L j hj v hv η n) t =
      mechanismAtHistory (dpCompactPartitionGaussianRelease (f (j t)) (hf (j t))
        (q (j t)) (hq (j t)) (L (j t)) v hv η n) t := by
  apply Mechanism.ext
  apply Kernel.ext
  intro S
  simp only [mechanismAtHistory, Kernel.comap_apply,
    dpCompactPartitionFamilyRelease, selectedKernel_apply]

theorem dpCompactPartitionFamilyRelease_isApproxDP (d : I → ℕ)
    (f : (i : I) → X → Option (Fin (d i))) (hf : ∀ i, Measurable (f i))
    (q : (i : I) → T → CategoricalParameter (d i)) (hq : ∀ i, Measurable (q i))
    (L : (i : I) → ProfileKernel κ (CountChannelCentered (Option (Fin (d i)))) (E m))
    (j : T → I) (hj : Measurable j) (v : ℝ) (hv : 0 ≤ v) {ε δ : ℝ}
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (n : ℕ) (t : T) :
    IsApproxDP (mechanismAtHistory (dpCompactPartitionFamilyRelease d f hf q hq L j hj
      v hv (dpCalibratedEta κ ε δ) n) t) ε δ := by
  rw [dpCompactPartitionFamilyRelease_atHistory]
  exact dpCompactPartitionGaussianRelease_isApproxDP _ _ _ _ _ v hv hκ hκ1 hε hδ n t

theorem dpCompactPartitionFamilyRelease_mechanismRisk (d : I → ℕ)
    (f : (i : I) → X → Option (Fin (d i))) (hf : ∀ i, Measurable (f i))
    (q : (i : I) → T → CategoricalParameter (d i)) (hq : ∀ i, Measurable (q i))
    (L : (i : I) → ProfileKernel κ (CountChannelCentered (Option (Fin (d i)))) (E m))
    (j : T → I) (hj : Measurable j) (a lam : ℝ) (hv : 0 ≤ (1 - a) * lam)
    (η : ℝ) (n : ℕ) (P : ProbabilityMeasure X) (t : T)
    (loss : E m → ℝ≥0∞) (hloss : Measurable loss) :
    mechanismRisk (mechanismAtHistory (dpCompactPartitionFamilyRelease d f hf q hq L j hj
        ((1 - a) * lam) hv η n) t) (iidLaw (P : Measure X) n) loss =
      profileRisk (L (j t))
        (countChannelCompletedLaw (P.map (hf (j t)).aemeasurable) (q (j t) t) η n a lam) loss := by
  rw [dpCompactPartitionFamilyRelease_atHistory]
  exact dpCompactPartitionGaussianRelease_mechanismRisk _ _ _ _ _ a lam hv η n P t loss hloss

/-- The actual two-block estimator with the pilot retained only internally. -/
def dpCompactGeneralTwoStageEstimator {n₁ n₂ : ℕ}
    (M : Mechanism X T n₁) (d : I → ℕ)
    (f : (i : I) → X → Option (Fin (d i))) (hf : ∀ i, Measurable (f i))
    (q : (i : I) → T → CategoricalParameter (d i)) (hq : ∀ i, Measurable (q i))
    (L : (i : I) → ProfileKernel κ (CountChannelCentered (Option (Fin (d i)))) (E m))
    (j : T → I) (hj : Measurable j) (v : ℝ) (hv : 0 ≤ v)
    (η c : ℝ) (ψ : T → E m) (hψ : Measurable ψ) : EstimatorKernel X (n₁ + n₂) m :=
  (adaptiveBlockMechanism M
    (dpCompactPartitionFamilyRelease d f hf q hq L j hj v hv η n₂)).postprocess
    (fun tz => ψ tz.1 + c • tz.2) ((hψ.comp measurable_fst).add (measurable_const.smul measurable_snd))

theorem dpCompactGeneralTwoStageEstimator_isApproxDP {n₁ n₂ : ℕ}
    (M : Mechanism X T n₁) (d : I → ℕ)
    (f : (i : I) → X → Option (Fin (d i))) (hf : ∀ i, Measurable (f i))
    (q : (i : I) → T → CategoricalParameter (d i)) (hq : ∀ i, Measurable (q i))
    (L : (i : I) → ProfileKernel κ (CountChannelCentered (Option (Fin (d i)))) (E m))
    (j : T → I) (hj : Measurable j) (v : ℝ) (hv : 0 ≤ v)
    (c : ℝ) (ψ : T → E m) (hψ : Measurable ψ)
    {ε δ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hM : IsApproxDP M ε δ) :
    IsApproxDP (dpCompactGeneralTwoStageEstimator (n₂ := n₂) M d f hf q hq L j hj v hv
      (dpCalibratedEta κ ε δ) c ψ hψ) ε δ := by
  unfold dpCompactGeneralTwoStageEstimator
  apply IsApproxDP.postprocess
  apply isApproxDP_adaptiveBlockMechanism_sameBudget _ _ hM
  intro t
  exact dpCompactPartitionFamilyRelease_isApproxDP d f hf q hq L j hj v hv hκ hκ1 hε hδ n₂ t

/-- Exact full iid risk for arbitrary measurable nonnegative loss, including
infinite values. Independence comes from the actual iid sample split. -/
theorem dpCompactGeneralTwoStageEstimator_mechanismRisk {n₁ n₂ : ℕ}
    (M : Mechanism X T n₁) (d : I → ℕ)
    (f : (i : I) → X → Option (Fin (d i))) (hf : ∀ i, Measurable (f i))
    (q : (i : I) → T → CategoricalParameter (d i)) (hq : ∀ i, Measurable (q i))
    (L : (i : I) → ProfileKernel κ (CountChannelCentered (Option (Fin (d i)))) (E m))
    (j : T → I) (hj : Measurable j) (a lam : ℝ) (hv : 0 ≤ (1 - a) * lam)
    (η c : ℝ) (ψ : T → E m) (hψ : Measurable ψ) (P : ProbabilityMeasure X)
    (loss : E m → ℝ≥0∞) (hloss : Measurable loss) :
    mechanismRisk (dpCompactGeneralTwoStageEstimator (n₂ := n₂) M d f hf q hq L j hj
      ((1 - a) * lam) hv η c ψ hψ) (iidLaw (P : Measure X) (n₁ + n₂)) loss =
      ∫⁻ t, profileRisk (L (j t))
        (countChannelCompletedLaw (P.map (hf (j t)).aemeasurable) (q (j t) t) η n₂ a lam)
        (fun z => loss (ψ t + c • z)) ∂iidOutputLaw M (P : Measure X) := by
  have hread : Measurable (fun z : T × E m => ψ z.1 + c • z.2) :=
    (hψ.comp measurable_fst).add (measurable_const.smul measurable_snd)
  have hpair : Measurable (fun z : T × E m => loss (ψ z.1 + c • z.2)) := hloss.comp hread
  rw [mechanismRisk_iidOutputLaw _ _ _ hloss, dpCompactGeneralTwoStageEstimator,
    iidOutputLaw_postprocess_lintegral _ _ _ hread _ hloss,
    adaptiveBlockMechanism_iid_lintegral _ _ _ _ hpair]
  apply lintegral_congr
  intro t
  have ht : Measurable (fun z => loss (ψ t + c • z)) :=
    hloss.comp (measurable_const.add (measurable_const.smul measurable_id))
  rw [iidOutputLaw, Measure.lintegral_bind (mechanismAtHistory _ t).kernel.aemeasurable ht.aemeasurable]
  exact dpCompactPartitionFamilyRelease_mechanismRisk d f hf q hq L j hj a lam hv η n₂ P t _ ht


/-- The full iid risk retains all pilot histories, including those on which
some cells of the selected partition have zero true probability. -/
theorem dpCompactGeneralTwoStageEstimator_projected_risk_le {n₁ n₂ : ℕ}
    (M : Mechanism X T n₁) (d : I → ℕ)
    (f : (i : I) → X → Option (Fin (d i))) (hf : ∀ i, Measurable (f i))
    (q : (i : I) → T → CategoricalParameter (d i)) (hq : ∀ i, Measurable (q i))
    (L : (i : I) → ProfileKernel κ (CountChannelCentered (Option (Fin (d i)))) (E m))
    (j : T → I) (hj : Measurable j) (a lam : ℝ) (hv : 0 ≤ (1 - a) * lam)
    (η c : ℝ) (ψ : T → E m) (hψ : Measurable ψ) (P : ProbabilityMeasure X)
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    {ρ R D : ℝ} (hρ : 0 ≤ ρ) (hR : 0 < R) (θ : E m)
    (d₀ : T → ℝ) (hd₀ : Measurable d₀)
    (hcenter : ∀ t, weightedNorm W (ψ t - θ) ≤ D * d₀ t)
    (g : T → ℝ≥0∞) (hg : Measurable g)
    (hgood : ∀ t, d₀ t ≤ R →
      profileRisk (dpCompactProjectedKernel (L (j t)) W ρ)
        (countChannelCompletedLaw (P.map (hf (j t)).aemeasurable) (q (j t) t) η n₂ a lam)
        (fun z => quadraticLoss W θ (ψ t + c • z)) ≤ g t) :
    mechanismRisk (dpCompactGeneralTwoStageEstimator (n₂ := n₂) M d f hf q hq
      (fun i => dpCompactProjectedKernel (L i) W ρ) j hj ((1 - a) * lam) hv η c ψ hψ)
      (iidLaw (P : Measure X) (n₁ + n₂)) (quadraticLoss W θ) ≤
        (∫⁻ t, g t ∂iidOutputLaw M (P : Measure X)) +
          ENNReal.ofReal (2 * D ^ 2 / R ^ 2 + (2 * c ^ 2 * ρ ^ 2) / R ^ 4) *
            ∫⁻ t, ENNReal.ofReal (d₀ t ^ 4) ∂iidOutputLaw M (P : Measure X) := by
  rw [dpCompactGeneralTwoStageEstimator_mechanismRisk M d f hf q hq _ j hj a lam hv η c ψ hψ P
    _ (measurable_quadraticLoss W θ)]
  apply lintegral_le_localRisk_add_fourthMoment _ _ g hg d₀ hd₀ hR
    (by positivity : 0 ≤ 2 * D ^ 2) (by positivity : 0 ≤ 2 * c ^ 2 * ρ ^ 2) hgood
  intro t _
  apply (dpCompactProjectedRisk_affine_le (L (j t)) _ W hW hρ (ψ t) θ c).trans
  apply ENNReal.ofReal_le_ofReal
  have hs := pow_le_pow_left₀ (weightedNorm_nonneg W (ψ t - θ)) (hcenter t) 2
  nlinarith

/-- Exact heterogeneous partition realization of the finite-regime compact
estimator. One finite partition family, measurable centers, projected kernels
and selector are fixed before the sample size, and the given pilot is used
in the actual count / Gaussian-completion / affine-readout mechanism. -/
def DPCompactGeneralConstruction
    {X : Type*} [MeasurableSpace X] {p m : ℕ}
    (ψ : E p → E m) (W : E m →L[ℝ] E m)
    (κ lam a R : ℝ) {K : Set (E p)} (u b : ℕ → ℕ) (ε δ : ℕ → ℝ)
    (pilot : (n : ℕ) → Mechanism X K (u n))
    (Est : (n : ℕ) → Mechanism X (E m) (u n + b n)) : Prop :=
  ∃ (s : Finset K) (d : s → ℕ)
    (f : (i : s) → X → Option (Fin (d i))) (hf : ∀ i, Measurable (f i))
    (q : (i : s) → K → CategoricalParameter (d i)) (hq : ∀ i, Measurable (q i))
    (L : (i : s) → ProfileKernel κ (CountChannelCentered (Option (Fin (d i)))) (E m))
    (j : K → s) (hj : Measurable j) (c : ℝ), 0 < c ∧
    ∃ (hψ : Measurable (fun t : K => ψ t.val)) (hv : 0 ≤ (1 - a) * lam), ∀ n,
      Est n = dpCompactGeneralTwoStageEstimator (n₂ := b n) (pilot n) d f hf q hq
        (fun i => dpCompactProjectedKernel (L i) W (c * (1 + R))) j hj ((1 - a) * lam) hv
        (dpCalibratedEta κ (ε n) (δ n))
        (Real.sqrt (dpSigmaSq (b n) (ε n) (δ n)) * dpBlockOutputScale a lam)
        (fun t => ψ t.val) hψ

end FormalDP
