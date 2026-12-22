import FormalDP.Papers.PreciseEfficiency.Setup.DPCountChannelLattice
import FormalDP.PrivateStatistics.DPExpandingWindowConcrete
import FormalDP.PrivateStatistics.DPCountChannelSharpModulus
import FormalDP.PrivateStatistics.Risk.CountProfile
import FormalDP.PrivateStatistics.Risk.ApproximateDP
import FormalDP.Probability.KernelWeakConvergence
import FormalDP.Probability.WeakApproximation
import FormalDP.Papers.PreciseEfficiency.Setup.DPGroupProfileLimit
import FormalDP.Papers.PreciseEfficiency.Setup.DPCountStateLimit

/-!
# Finite-window count transfer for approximate DP

The transition-regime argument uses
`lem:finite-window-count-transfer` and `eq:gaussian-kernel-output-mixture`.

For any preselected subsequence of actual finite-alphabet private mechanisms,
`exists_countChannel_model_iid_output_profile_subseq` constructs one refinement
and one profile kernel representing every local iid output limit. The model
supplies only the derivative of its categorical probability map and the raw
budget limits. It does not supply a CLT, fiber limit, output limit, or rank
condition. Compact outputs include the one-point compactification of actions.

The proof uses exact count symmetrization, a globally linear TV bound on the
actual half-L¹ lattice, canonical shadows, group-privacy limits at all κ
endpoints, and common compact-output selection. The embedded-lattice mixture
theorem uses bounded-Lipschitz test extensions, not the false assertion that
tightness makes the complement of one fixed compact set vanish.

The generic risk lemmas retain their reusable output-convergence hypothesis.
The concrete categorical theorems below discharge that hypothesis, restore
one real-valued profile kernel for all directions, and prove the normalized
moving-target lower bound over the entire original-budget DP class. The
matching finite-window equality is assembled in `Efficiency/DP/CountPartitionRisk`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace FormalDP

/-! ## 1. Segment 1 — the seam with the risk functional

The count reduction itself is `Mechanism.exists_private_countChannel_isApproxDP`
(`PrivateStatistics/DPExperimentReduction.lean`).  The two lemmas below name
the two halves that the risk assembly consumes. -/

section CountReduction

variable {X Y W : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace W]
  [Fintype X] [MeasurableSingletonClass X] {n : ℕ}

/-- **Segment 1, the risk seam.**  Reading out the count channel costs nothing:
the readout risk of the count experiment equals the readout risk of the actual
mechanism, for every iid input law.  This is
`Mechanism.countReadoutChannel_iidLaw`
(`PrivateStatistics/DPCountReadout.lean`) pushed through the lintegral, and
it is what makes the manuscript's `inf_{ψ̂_n : (ε_n,δ_n)-DP}` the same as an
`inf` over count channels. -/
theorem finiteWindow_countReadout_risk_eq
    (M : Mechanism X Y n) (f : Y → W) (hf : Measurable f)
    (P : Measure X) [IsProbabilityMeasure P] (loss : W → ℝ≥0∞) :
    (∫⁻ w, loss w ∂(M.countReadoutChannel f hf ∘ₘ iidCountLaw P n)) =
      ∫⁻ w, loss w ∂((M.postprocess f hf).kernel ∘ₘ iidLaw P n) := by
  rw [Mechanism.countReadoutChannel_iidLaw M f hf P]

/-- **Segment 1, the privacy half.**  The count channel obeys the same
`(ε,δ)`-DP inequality as the mechanism, but with respect to count adjacency
`CountAdjacent` on attainable count profiles.  This is
`Mechanism.countChannel_isApproxDP`
(`PrivateStatistics/DPExperimentReduction.lean`), recorded here in the
`IsApproxDPKernel`-free eventwise form used by the assembly. -/
theorem finiteWindow_countChannel_isApproxDP
    (M : Mechanism X Y n) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hM : IsApproxDP M ε δ) :
    ∀ c c' : DatasetCountProfile X n, CountAdjacent c c' → ∀ A : Set Y, MeasurableSet A →
      M.countChannel c A ≤ approxDPFactor ε * M.countChannel c' A + approxDPDefect δ :=
  M.countChannel_isApproxDP hε hδ hM

end CountReduction

/-! ## Actual finite-alphabet fibers and their mixed iid output

The same subsequence and profile kernel work for every local sampling law.
The TV estimate is global on the actual lattice; bounded-Lipschitz extensions
in `kernelOutputProbabilityMeasure_tendsto_of_embedded_lattice` handle the
moving input law without requiring a fixed compact set to have vanishing tail.
-/

section ActualCountOutput

variable {X Y Z : Type*} [Fintype X] [MeasurableSpace X]
  [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSpace Z] {m : ℕ}

/-- The actual count readout is TV-Lipschitz with constant one in the original
half-L¹ lattice coordinates. Zero budgets are included. -/
theorem countChannelReadout_probabilityTV_le_dist
    (π₀ : X → ℝ) (hπ1 : ∑ a, π₀ a = 1)
    {n : ℕ} (M : Mechanism X Y n) (f : Y → Z) (hf : Measurable f)
    {ε δ : ℝ} (hM : IsApproxDP M ε δ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (c c' : DatasetCountProfile X n) :
    probabilityTV (M.countReadoutChannel f hf c) (M.countReadoutChannel f hf c') ≤
      ENNReal.ofReal (dist
        (countChannelLatticePoint (fun _ => dpGamma ε δ) π₀ hπ1 c)
        (countChannelLatticePoint (fun _ => dpGamma ε δ) π₀ hπ1 c')) := by
  classical
  rw [countChannelLatticePoint_dist, abs_of_nonneg (dpGamma_nonneg hε hδ)]
  exact M.countReadoutChannel_probabilityTV_le_halfL1 f hf hM hε hδ c c'

/-- Canonical shadows give the exact group coefficients at every limiting
share, including κ=0 and κ=1 and finite zero-budget prefixes. -/
theorem countChannelShadow_group_limits
    (e : X ≃ Fin (m + 1)) (π₀ : X → ℝ)
    (hπ0 : ∀ a, 0 < π₀ a) (hπ1 : ∑ a, π₀ a = 1)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {κ : ℝ} (hk : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hκ0 : 0 ≤ κ) (x y : CountChannelCentered X) :
    let C := fun n x => countChannelShadowProfile e
      (fun n => dpGamma (ε n) (δ n)) π₀ (fun a => (hπ0 a).le) hπ1 n x
    Tendsto (fun n => approxDPFactor (ε n) ^ countSurplus (C n x) (C n y))
      atTop (𝓝 (profileFactor κ (dist x y))) ∧
    Tendsto (fun n => approxDPDefect (δ n) * approxDPGeom (approxDPFactor (ε n))
      (countSurplus (C n x) (C n y))) atTop (𝓝 (profileDefect κ (dist x y))) := by
  classical
  dsimp only
  let γ := fun n => dpGamma (ε n) (δ n)
  let C := fun n x => countChannelShadowProfile e γ π₀ (fun a => (hπ0 a).le) hπ1 n x
  have hs (z : CountChannelCentered X) :=
    tendsto_countChannelShadow_of_tendsto e γ π₀ hπ0 hπ1 hγ0 hτ z
  have hd : Tendsto (fun n => (countSurplus (C n x) (C n y) : ℝ) * γ n)
      atTop (𝓝 (dist x y)) := by
    apply ((hs x).dist (hs y)).congr'
    filter_upwards [] with n
    change dist (countChannelLatticePoint γ π₀ hπ1 (C n x))
      (countChannelLatticePoint γ π₀ hπ1 (C n y)) = _
    rw [countChannelLatticePoint_dist, abs_of_nonneg (dpGamma_nonneg (hε n) (hδ n)),
      countSurplus_cast_eq_halfL1, mul_comm]
  have he0 := ((dpGamma_tendsto_zero_iff_of_nonneg ε δ hε hδ).mp hγ0).1
  have hγ := dpGamma_eventually_ne_zero_of_dpTau_tendsto_atTop ε δ hε hδ hτ
  exact ⟨dpGroup_factor_tendsto ε δ _ he0 hk hγ hd,
    dpGroup_defect_tendsto ε δ _ hε hδ he0 hk hκ0 dist_nonneg hγ hd⟩

variable [PseudoMetricSpace Z] [BorelSpace Z]

/-- All canonical count fibers converge to a single profile kernel along one
refinement of an arbitrary preselected subsequence. The output space may be
the one-point compactification of the estimator's Euclidean action space. -/
theorem exists_countChannel_profile_kernel_all_along
    [T2Space Z] [SecondCountableTopology Z] [CompactSpace Z]
    (e : X ≃ Fin (m + 1)) (π₀ : X → ℝ)
    (hπ0 : ∀ a, 0 < π₀ a) (hπ1 : ∑ a, π₀ a = 1)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {κ : ℝ} (hk : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (M : ∀ n, Mechanism X Y n) (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (f : ℕ → Y → Z) (hf : ∀ n, Measurable (f n))
    (v : ℕ → ℕ) (hv : StrictMono v) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ ∃ K : ProfileKernel κ (CountChannelCentered X) Z,
      ∀ x : CountChannelCentered X, Tendsto
        (fun n => countReadoutLaw M f hf
          (fun x n => countChannelShadowProfile e (fun n => dpGamma (ε n) (δ n))
            π₀ (fun a => (hπ0 a).le) hπ1 n x) x (v (u n))) atTop
        (𝓝 (⟨K.kernel x, inferInstance⟩ : ProbabilityMeasure Z)) := by
  classical
  let γ := fun n => dpGamma (ε n) (δ n)
  let C := fun x n => countChannelShadowProfile e γ π₀ (fun a => (hπ0 a).le) hπ1 n x
  have hγne := dpGamma_eventually_ne_zero_of_dpTau_tendsto_atTop ε δ hε hδ hτ
  have hκ0 : 0 ≤ κ := ge_of_tendsto hk (hγne.mono fun n hn =>
    dpKappa_nonneg_of_ne_zero (hε n) (hδ n) hn)
  have hκ1 : κ ≤ 1 := le_of_tendsto hk (hγne.mono fun n hn =>
    dpKappa_le_one_of_ne_zero (hε n) (hδ n) hn)
  obtain ⟨D, hD, hDense⟩ := TopologicalSpace.exists_countable_dense (CountChannelCentered X)
  let μ : D → ℕ → ProbabilityMeasure Z := fun x n => countReadoutLaw M f hf C x (v n)
  let c : D → D → ℕ → ℝ≥0∞ := fun x y n =>
    approxDPFactor (ε (v n)) ^ countSurplus (C x (v n)) (C y (v n))
  let b : D → D → ℕ → ℝ≥0∞ := fun x y n =>
    approxDPDefect (δ (v n)) * approxDPGeom (approxDPFactor (ε (v n)))
      (countSurplus (C x (v n)) (C y (v n)))
  have hc : ∀ x y : D, Tendsto (c x y) atTop
      (𝓝 (profileFactor κ (dist (x : CountChannelCentered X) y))) := by
    intro x y
    exact (countChannelShadow_group_limits e π₀ hπ0 hπ1 ε δ hε hδ hγ0 hτ hk hκ0 x y).1.comp
      hv.tendsto_atTop
  have hb : ∀ x y : D, Tendsto (b x y) atTop
      (𝓝 (profileDefect κ (dist (x : CountChannelCentered X) y))) := by
    intro x y
    exact (countChannelShadow_group_limits e π₀ hπ0 hπ1 ε δ hε hδ hγ0 hτ hk hκ0 x y).2.comp
      hv.tendsto_atTop
  have hineq : ∀ x y, ∀ᶠ n in atTop, ∀ A : Set Z, MeasurableSet A →
      (μ x n : Measure Z) A ≤ c x y n * (μ y n : Measure Z) A + b x y n := by
    intro x y
    filter_upwards [] with n A hA
    exact (M (v n)).countReadoutChannel_event_le_of_chain (f (v n)) (hf (v n))
      (hM (v n)) (hε (v n)) (hδ (v n)) _ _ A hA
  obtain ⟨u, hu, law, hweakD, K, hK⟩ :=
    exists_common_profile_subseq_dense_kernel hD hDense κ hκ0 hκ1 μ c b hc hb hineq
  let P := fun x n => countReadoutLaw M f hf C x (v (u n))
  let L : CountChannelCentered X → ProbabilityMeasure Z := fun x => ⟨K.kernel x, inferInstance⟩
  have hL : Continuous L := by
    apply ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr
    intro F
    exact (K.boundedLipschitzLift hκ0 hκ1 F).continuous
  have hweak : ∀ x, x ∈ D → Tendsto (P x) atTop (𝓝 (L x)) := by
    intro x hx
    have heq : law ⟨x, hx⟩ = L x := Subtype.ext (hK ⟨x, hx⟩).symm
    simpa only [heq, μ, P, Function.comp_def] using hweakD ⟨x, hx⟩
  have hTV : ∀ x y, limsup (fun n => probabilityTV (P x n : Measure Z)
      (P y n : Measure Z)) atTop ≤ ENNReal.ofReal (dist x y) := by
    intro x y
    let sx := fun n => countChannelShadow e γ π₀ (fun a => (hπ0 a).le) hπ1 (v (u n)) x
    let sy := fun n => countChannelShadow e γ π₀ (fun a => (hπ0 a).le) hπ1 (v (u n)) y
    have hx := (tendsto_countChannelShadow_of_tendsto e γ π₀ hπ0 hπ1 hγ0 hτ x).comp
      (hv.comp hu).tendsto_atTop
    have hy := (tendsto_countChannelShadow_of_tendsto e γ π₀ hπ0 hπ1 hγ0 hτ y).comp
      (hv.comp hu).tendsto_atTop
    have hdist : Tendsto (fun n => dist (sx n) (sy n)) atTop (𝓝 (dist x y)) := hx.dist hy
    have hbound : ∀ n, probabilityTV (P x n : Measure Z) (P y n : Measure Z) ≤
        ENNReal.ofReal (dist (sx n) (sy n)) := by
      intro n
      exact countChannelReadout_probabilityTV_le_dist π₀ hπ1 (M (v (u n)))
        (f (v (u n))) (hf (v (u n))) (hM (v (u n))) (hε (v (u n))) (hδ (v (u n))) _ _
    exact (Filter.limsup_le_limsup (Eventually.of_forall hbound)).trans_eq
      (ENNReal.tendsto_ofReal hdist).limsup_eq
  have hall := probabilityMeasure_tendsto_of_dense_weak_fiber_extension hDense P L hL hweak
    1 (by norm_num) (by simpa using hTV)
  exact ⟨u, hu, K, hall⟩

/-- Actual finite-alphabet iid outputs converge after mixing the count fibers.
Only input-law convergence and fiber convergence are inputs; measurability,
shadowing, the TV constant and the exact original iid output identity are proved. -/
theorem tendsto_actual_countChannel_iid_output_of_fibers
    (e : X ≃ Fin (m + 1)) (π₀ : X → ℝ)
    (hπ0 : ∀ a, 0 < π₀ a) (hπ1 : ∑ a, π₀ a = 1)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (M : ∀ n, Mechanism X Y n) (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (f : ℕ → Y → Z) (hf : ∀ n, Measurable (f n))
    (v : ℕ → ℕ) (hv : StrictMono v)
    (hγne : ∀ n, dpGamma (ε (v n)) (δ (v n)) ≠ 0)
    (P : ℕ → ProbabilityMeasure X) (Q : ProbabilityMeasure (CountChannelCentered X))
    (hinput : Tendsto (fun n => countChannelStateLaw (P (v n))
      (fun n => dpGamma (ε n) (δ n)) π₀ hπ1 (v n)) atTop (𝓝 Q))
    (L : Kernel (CountChannelCentered X) Z) [IsMarkovKernel L]
    (hfiber : ∀ x, Tendsto (fun n => countReadoutLaw M f hf
      (fun x n => countChannelShadowProfile e (fun n => dpGamma (ε n) (δ n))
        π₀ (fun a => (hπ0 a).le) hπ1 n x) x (v n)) atTop
      (𝓝 (⟨L x, inferInstance⟩ : ProbabilityMeasure Z))) :
    Tendsto (fun n => (⟨((M (v n)).postprocess (f (v n)) (hf (v n))).kernel ∘ₘ
      iidLaw (P (v n) : Measure X) (v n), inferInstance⟩ : ProbabilityMeasure Z))
      atTop (@nhds (ProbabilityMeasure Z) ProbabilityMeasure.instTopologicalSpace
        (kernelOutputProbabilityMeasure L Q)) := by
  classical
  letI : Nonempty X := ⟨e.symm 0⟩
  let γ := fun n => dpGamma (ε n) (δ n)
  let emb := fun n => countChannelLatticePoint γ π₀ hπ1 (n := v n)
  have he : ∀ n, MeasurableEmbedding (emb n) :=
    fun n => countChannelLatticePoint_measurableEmbedding γ π₀ hπ1 (hγne n)
  let K := fun n => (M (v n)).countReadoutChannel (f (v n)) (hf (v n))
  let Pn : ∀ n, ProbabilityMeasure (DatasetCountProfile X (v n)) := fun n =>
    ⟨iidCountLaw (P (v n) : Measure X) (v n), inferInstance⟩
  let a := fun n x => countChannelShadowProfile e γ π₀ (fun a => (hπ0 a).le) hπ1 (v n) x
  have ha : ∀ x, Tendsto (fun n => emb n (a n x)) atTop (𝓝 x) := fun x =>
    (tendsto_countChannelShadow_of_tendsto e γ π₀ hπ0 hπ1 hγ0 hτ x).comp hv.tendsto_atTop
  have hTV : ∀ n c c', (probabilityTV (K n c) (K n c')).toReal ≤
      (1 : ℝ≥0) * dist (emb n c) (emb n c') := by
    intro n c c'
    have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (countChannelReadout_probabilityTV_le_dist π₀ hπ1 (M (v n)) (f (v n)) (hf (v n))
        (hM (v n)) (hε (v n)) (hδ (v n)) c c')
    rw [ENNReal.toReal_ofReal dist_nonneg] at hb
    simpa only [NNReal.coe_one, one_mul, K, emb, countChannelLatticePoint_dist, γ] using hb
  have hmix := kernelOutputProbabilityMeasure_tendsto_of_embedded_lattice
    emb he K Pn Q hinput L a ha 1 hTV hfiber
  apply hmix.congr'
  filter_upwards [] with n
  apply Subtype.ext
  exact (M (v n)).countReadoutChannel_iidLaw (f (v n)) (hf (v n)) (P (v n) : Measure X)

/-- A single actual profile kernel represents all weak count-state limits of
all sampling-law sequences, after one refinement of a preselected subsequence.
No output limit or conditional-fiber convergence is supplied by the caller. -/
theorem exists_countChannel_actual_iid_output_profile_subseq_of_preselected
    [T2Space Z] [SecondCountableTopology Z] [CompactSpace Z]
    (e : X ≃ Fin (m + 1)) (π₀ : X → ℝ)
    (hπ0 : ∀ a, 0 < π₀ a) (hπ1 : ∑ a, π₀ a = 1)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {κ : ℝ} (hk : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (M : ∀ n, Mechanism X Y n) (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (f : ℕ → Y → Z) (hf : ∀ n, Measurable (f n))
    (v : ℕ → ℕ) (hv : StrictMono v) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ ∃ K : ProfileKernel κ (CountChannelCentered X) Z,
      ∀ (P : ℕ → ProbabilityMeasure X) (Q : ProbabilityMeasure (CountChannelCentered X)),
        Tendsto (fun n => countChannelStateLaw (P (v (u n)))
          (fun n => dpGamma (ε n) (δ n)) π₀ hπ1 (v (u n))) atTop (𝓝 Q) →
        Tendsto (fun n => (⟨((M (v (u n))).postprocess (f (v (u n))) (hf (v (u n)))).kernel ∘ₘ
          iidLaw (P (v (u n)) : Measure X) (v (u n)), inferInstance⟩ : ProbabilityMeasure Z))
          atTop (@nhds (ProbabilityMeasure Z) ProbabilityMeasure.instTopologicalSpace
            (kernelOutputProbabilityMeasure K.kernel Q)) := by
  obtain ⟨u₀, hu₀, K, hK⟩ := exists_countChannel_profile_kernel_all_along
    e π₀ hπ0 hπ1 ε δ hε hδ hγ0 hτ hk M hM f hf v hv
  have hγne := dpGamma_eventually_ne_zero_of_dpTau_tendsto_atTop ε δ hε hδ hτ
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hv.comp hu₀).tendsto_atTop.eventually hγne)
  let w : ℕ → ℕ := fun n => n + N
  have hw : StrictMono w := fun _ _ h => Nat.add_lt_add_right h N
  let u := u₀ ∘ w
  have hu : StrictMono u := hu₀.comp hw
  refine ⟨u, hu, K, ?_⟩
  intro P Q hinput
  apply tendsto_actual_countChannel_iid_output_of_fibers e π₀ hπ0 hπ1 ε δ hε hδ hγ0 hτ
    M hM f hf (v ∘ u) (hv.comp hu) (fun n => hN (n + N) (by omega)) P Q hinput K.kernel
  intro x
  exact (hK x).comp hw.tendsto_atTop

/-- The Gaussian mixture of `eq:gaussian-kernel-output-mixture` for every
local parameter of a differentiable finite-alphabet model. A common kernel
and subsequence are constructed from the original private estimators and
budgets, without any supplied CLT, output limit, or full-rank condition. -/
theorem exists_countChannel_model_iid_output_profile_subseq
    [T2Space Z] [SecondCountableTopology Z] [CompactSpace Z]
    {p d : ℕ} (q : E p → CategoricalParameter d) (θ₀ : E p) (B : E p →L[ℝ] E d)
    (hq : HasFDerivAt (fun θ => (q θ).val) B θ₀)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {lam κ : ℝ} (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam))
    (hk : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (M : ∀ n, Mechanism (Option (Fin d)) Y n)
    (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (f : ℕ → Y → Z) (hf : ∀ n, Measurable (f n))
    (v : ℕ → ℕ) (hv : StrictMono v) :
    ∃ u : ℕ → ℕ, StrictMono u ∧
      ∃ K : ProfileKernel κ (CountChannelCentered (Option (Fin d))) Z,
        ∀ h : E p, Tendsto
          (fun n => (⟨((M (v (u n))).postprocess (f (v (u n))) (hf (v (u n)))).kernel ∘ₘ
            iidLaw (categoricalLaw (q (θ₀ +
              Real.sqrt (dpSigmaSq (v (u n)) (ε (v (u n))) (δ (v (u n)))) • h)))
              (v (u n)), inferInstance⟩ : ProbabilityMeasure Z)) atTop
          (@nhds (ProbabilityMeasure Z) ProbabilityMeasure.instTopologicalSpace
            (kernelOutputProbabilityMeasure K.kernel
              ((countStateLimitLaw (categoricalCountCovarianceFactor (q θ₀))
                lam (Real.sqrt (1 + lam)) (B h)).map
                  countStateCenteredEmbedding_measurable.aemeasurable))) := by
  have hγ0 := countState_tendsto_zero_of_nat_mul_sq_tendsto
    (fun n => dpGamma (ε n) (δ n)) (fun n => dpGamma_nonneg (hε n) (hδ n)) hlam
  let e : Option (Fin d) ≃ Fin (d + 1) := Fintype.equivFinOfCardEq (by simp)
  obtain ⟨u, hu, K, hK⟩ := exists_countChannel_actual_iid_output_profile_subseq_of_preselected
    e (categoricalWeight (q θ₀).val) (categoricalWeight_pos (q θ₀))
    (categoricalWeight_sum (q θ₀).val) ε δ hε hδ hγ0 hτ hk M hM f hf v hv
  refine ⟨u, hu, K, fun h => ?_⟩
  exact hK (fun n => ⟨categoricalLaw (q (θ₀ +
    Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h)), inferInstance⟩) _
      ((countChannelStateLaw_tendsto_of_differentiable_model q θ₀ B hq ε δ hε hδ hτ hlam h).comp
        (hv.comp hu).tendsto_atTop)

/-- The common Gaussian mixture limit for an arbitrary Euclidean estimator,
after one-point compactification. The readout may be its sample-dependent
normalization, and the common profile kernel is selected before all local h. -/
theorem exists_countChannel_model_iid_output_onePoint_profile_subseq
    {p d a : ℕ} (q : E p → CategoricalParameter d) (θ₀ : E p) (B : E p →L[ℝ] E d)
    (hq : HasFDerivAt (fun θ => (q θ).val) B θ₀)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {lam κ : ℝ} (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam))
    (hk : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (M : ∀ n, Mechanism (Option (Fin d)) Y n)
    (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (f : ℕ → Y → E a) (hf : ∀ n, Measurable (f n))
    (v : ℕ → ℕ) (hv : StrictMono v) :
    ∃ u : ℕ → ℕ, StrictMono u ∧
      ∃ K : ProfileKernel κ (CountChannelCentered (Option (Fin d))) (OnePoint (E a)),
        ∀ h : E p, Tendsto
          (fun n => onePointMap (⟨((M (v (u n))).postprocess (f (v (u n))) (hf (v (u n)))).kernel ∘ₘ
            iidLaw (categoricalLaw (q (θ₀ +
              Real.sqrt (dpSigmaSq (v (u n)) (ε (v (u n))) (δ (v (u n)))) • h)))
              (v (u n)), inferInstance⟩ : ProbabilityMeasure (E a))) atTop
          (@nhds (ProbabilityMeasure (OnePoint (E a))) ProbabilityMeasure.instTopologicalSpace
            (kernelOutputProbabilityMeasure K.kernel
              ((countStateLimitLaw (categoricalCountCovarianceFactor (q θ₀))
                lam (Real.sqrt (1 + lam)) (B h)).map
                  countStateCenteredEmbedding_measurable.aemeasurable))) := by
  let metric : MetricSpace (OnePoint (E a)) := TopologicalSpace.metrizableSpaceMetric _
  let htop : (inferInstance : TopologicalSpace (OnePoint (E a))) =
      @UniformSpace.toTopologicalSpace (OnePoint (E a))
        (@PseudoMetricSpace.toUniformSpace (OnePoint (E a)) metric.toPseudoMetricSpace) := rfl
  letI : MetricSpace (OnePoint (E a)) := metric.replaceTopology htop
  let g := fun n y => (f n y : OnePoint (E a))
  have hg : ∀ n, Measurable (g n) := fun n => OnePoint.continuous_coe.measurable.comp (hf n)
  obtain ⟨u, hu, K, hK⟩ := exists_countChannel_model_iid_output_profile_subseq
    q θ₀ B hq ε δ hε hδ hτ hlam hk M hM g hg v hv
  refine ⟨u, hu, K, fun h => ?_⟩
  apply (hK h).congr'
  filter_upwards [] with n
  apply Subtype.ext
  let P := iidLaw (categoricalLaw (q (θ₀ +
    Real.sqrt (dpSigmaSq (v (u n)) (ε (v (u n))) (δ (v (u n)))) • h))) (v (u n))
  change ((M (v (u n))).postprocess (g (v (u n))) (hg (v (u n)))).kernel ∘ₘ P =
    Measure.map (fun z : E a => (z : OnePoint (E a)))
      (((M (v (u n))).postprocess (f (v (u n))) (hf (v (u n)))).kernel ∘ₘ P)
  rw [Measure.map_comp _ _ OnePoint.continuous_coe.measurable]
  congr 1
  funext S
  exact congrArg (fun L : Kernel (Dataset (Option (Fin d)) (v (u n))) (OnePoint (E a)) => L S)
    ((M (v (u n))).postprocess_comp (f (v (u n))) (hf (v (u n)))
      (fun z : E a => (z : OnePoint (E a))) OnePoint.continuous_coe.measurable).symm

end ActualCountOutput


/-! ## 2. Segment 2 — the concrete lattice producers of `hdistD` / `hdistΘ`

`exists_common_profile_subseq_dense_kernel_of_countReadoutChannel`
(`PrivateStatistics/DPCountChannelSharpModulus.lean`) takes, on the dense
set `D` and on the model slice `Θ`,

```
hdistD : ∀ i j : D, Tendsto (fun n => (countSurplus (C i n) (C j n) : ℝ) * γ n) atTop
            (𝓝 (dist (i : E) (j : E)))
hdistΘ : ∀ θ d,      Tendsto (fun n => (countSurplus (C' θ n) (C d n) : ℝ) * γ n) atTop
            (𝓝 (dist (a θ) (d : E)))
```

with `C` / `C'` supplied by `countChannelLatticeIndex` at, respectively, the
limiting lattice points and the lattice shadow of the model points (see the
module docstring of `Setup/DPCountChannelLattice.lean-601`).  Those two
inputs are produced here: the abstract lemma takes an arbitrary indexing map
`idx` together with a shadow `shadow` whose lattice point is `idx`, and the
concrete corollaries instantiate it at `countChannelShadow`. -/

section LatticeProducer

variable {X : Type*} [Fintype X] {m : ℕ}

/-- **The lattice producer, abstract form.**  If a shadow `shadow n x` is the
lattice point of an attainable count profile `idx n x`, and `shadow n x → x`,
then the `E_k`-distance `γ_n · countSurplus (idx n x) (idx n x')` converges to
`dist x x'`.  The proof is `eq:count-replacement-distance`
(`countChannelLatticePoint_dist`) plus the identity
`(countSurplus c c' : ℝ) = countProfileHalfL1 c c'`
(`PrivateStatistics/DPCountLatticeModulus.lean`) plus `γ_n > 0`. -/
theorem finiteWindow_surplus_tendsto_of_lattice_shadow
    (γ : ℕ → ℝ) (π₀ : X → ℝ) (hπ1 : ∑ a, π₀ a = 1) (hγpos : ∀ n, 0 < γ n)
    (idx : (n : ℕ) → CountChannelCentered X → DatasetCountProfile X n)
    (shadow : ℕ → CountChannelCentered X → CountChannelCentered X)
    (hidx : ∀ (n : ℕ) (x : CountChannelCentered X),
      countChannelLatticePoint γ π₀ hπ1 (idx n x) = shadow n x)
    (hshadow : ∀ x : CountChannelCentered X,
      Tendsto (fun n => shadow n x) atTop (𝓝 x))
    (b b' : CountChannelCentered X) :
    Tendsto (fun n => (countSurplus (idx n b) (idx n b') : ℝ) * γ n) atTop
      (𝓝 (dist b b')) := by
  have hkey : ∀ n : ℕ,
      (countSurplus (idx n b) (idx n b') : ℝ) * γ n = dist (shadow n b) (shadow n b') := by
    intro n
    have hdist : dist (countChannelLatticePoint γ π₀ hπ1 (idx n b))
        (countChannelLatticePoint γ π₀ hπ1 (idx n b'))
        = dist (shadow n b) (shadow n b') := by
      rw [hidx n b, hidx n b']
    rw [← hdist, countChannelLatticePoint_dist, countSurplus_cast_eq_halfL1,
      abs_of_pos (hγpos n)]
    ring
  have hlim : Tendsto (fun n => dist (shadow n b) (shadow n b')) atTop (𝓝 (dist b b')) :=
    (hshadow b).dist (hshadow b')
  simpa only [hkey] using hlim

/-- **The concrete producer: `hdistD` and `hdistΘ` of segment 2.**  The two
distance hypotheses of
`exists_common_profile_subseq_dense_kernel_of_countReadoutChannel` are the two
instantiations of this theorem, at `(b, b') = (i, j)` for the dense set
`D ⊆ E_k` (that is `hdistD`) and at `(b, b') = (a θ, (d : E_k))` for the model
slice (that is `hdistΘ`), with the stage-`n` count profile family supplied by
`countChannelLatticeIndex` at the lattice shadow of the point.

It is `finiteWindow_surplus_tendsto_of_lattice_shadow` at
`idx n x = countChannelLatticeIndex … n (countChannelShadow … n x)` and
`shadow n x = countChannelShadow … n x`: the shadow is a lattice point
(`countChannelShadow_mem_lattice`) whose lattice index is itself
(`countChannelLatticeIndex_spec`), and it converges to `x`
(`tendsto_countChannelShadow`).  Both statements use the original `CountChannelCentered X` distance. Its
Borel and second-countable structures are supplied by the shared setup. -/
theorem finiteWindow_latticeIndex_surplus_tendsto
    (e : X ≃ Fin (m + 1)) (γ : ℕ → ℝ) (π₀ : X → ℝ)
    (hγpos : ∀ n, 0 < γ n) (hπ0 : ∀ a, 0 < π₀ a) (hπ1 : ∑ a, π₀ a = 1)
    (hγ : Tendsto γ atTop (𝓝 0))
    (hγn : Tendsto (fun n : ℕ => (n : ℝ) * γ n) atTop atTop)
    (b b' : CountChannelCentered X) :
    Tendsto (fun n => (countSurplus
        (countChannelLatticeIndex e γ π₀ (fun a => (hπ0 a).le) hπ1 n
          (countChannelShadow e γ π₀ (fun a => (hπ0 a).le) hπ1 n b))
        (countChannelLatticeIndex e γ π₀ (fun a => (hπ0 a).le) hπ1 n
          (countChannelShadow e γ π₀ (fun a => (hπ0 a).le) hπ1 n b')) : ℝ) * γ n) atTop
      (𝓝 (dist b b')) := by
  refine finiteWindow_surplus_tendsto_of_lattice_shadow γ π₀ hπ1 hγpos
    (fun n x => countChannelLatticeIndex e γ π₀ (fun a => (hπ0 a).le) hπ1 n
      (countChannelShadow e γ π₀ (fun a => (hπ0 a).le) hπ1 n x))
    (fun n x => countChannelShadow e γ π₀ (fun a => (hπ0 a).le) hπ1 n x)
    (fun n x => ?_) (fun x => ?_) b b'
  · exact countChannelLatticeIndex_spec e γ π₀ (fun a => (hπ0 a).le) hπ1 n _
      (countChannelShadow_mem_lattice e γ π₀ (fun a => (hπ0 a).le) hπ1 n x)
  · exact tendsto_countChannelShadow e γ π₀ hγpos hπ0 hπ1 hγ hγn x
end LatticeProducer

/-! ## 3. Segments 4 and 5 — risk closure, the window supremum, and the `inf`

The manuscript's §"Lower bound: Gaussian state and risk closure" fixes `h ∈ H`
and applies Minkowski plus Portmanteau, then maximizes over `H`.  The
`sup_{h∈H}` is exchanged with the `liminf` *after* the pointwise bound, so the
result has the manuscript's quantifier order. -/

section RiskClosure

variable {Θ E W : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
  [PseudoMetricSpace W] [MeasurableSpace W] [BorelSpace W] [CompactSpace W]

/-- The stage-`n` worst-case risk sequence of the lower bound: the `sup_{h ∈ H}`
of the readout risks of an arbitrary family `out` of stage-`n` output laws.  In
the manuscript `out n h` is the law of `ψ̂_n` under `θ₀ + σ_n h` (with the
`σ_n^{-2}` absorbed by centering and scaling), and this is the sequence whose
`liminf` appears on the left of `eq:finite-window-risk-lower-bound`. -/
def finiteWindowSupRisk (loss : Θ → W → ℝ≥0∞) (out : ℕ → Θ → ProbabilityMeasure W)
    (H : Set Θ) (n : ℕ) : ℝ≥0∞ :=
  ⨆ h ∈ H, ∫⁻ w, loss h w ∂(out n h : Measure W)

/-- **Segments 4 + 5.**  If every stage-`n` output law converges weakly to the
kernel mixture `∫ K_x (input h)(dx)`, then the window risk of the limiting
profile kernel `K` is at most the `liminf` of the stage-`n` worst-case risks.

This is the manuscript's risk closure in full generality: `loss` is any
`ℝ≥0∞`-valued lower-semicontinuous function with a continuous monotone cap
exhaustion (the hypothesis `hcap`), the window `H` is arbitrary and fixed, and
the `⨆ h ∈ H` is taken *after* the pointwise Portmanteau bound.  The
manuscript's finite-action loss `‖z − Jh‖²_W` extended by `+∞` at the cemetery
point is the case `W = OnePoint Z` handled in §4 below.

`hcap` is the cap-exhaustion interface already used by
`PrivateStatistics/DPExpandingWindowCountRisk.lean`; it is exactly the shape
produced for the manuscript's loss by
`dpExpandingWindow_onePointSquaredLoss_hasCaps`, whose caps
`onePointSquaredLossCap target k` are the radial clips
`min (‖z − target‖²) k` and are continuous by
`continuous_onePointSquaredLossCap` (`Statistics/Decision/OnePointRisk.lean`).
It is a hypothesis rather than a conclusion because an *arbitrary*
lower-semicontinuous `ℝ≥0∞`-valued function need not be the supremum of
continuous real caps; the manuscript's specific loss is. -/
theorem finiteWindow_windowRisk_le_liminf_of_outputTendsto
    {κ : ℝ} (input : Θ → ProbabilityMeasure E) (loss : Θ → W → ℝ≥0∞) (H : Set Θ)
    (hcap : ∀ h : Θ, ∃ cap : ℕ → W → ℝ,
      (∀ k, Continuous (cap k)) ∧ (∀ k w, 0 ≤ cap k w) ∧
      (∀ k w, cap k w ≤ cap (k + 1) w) ∧
      (∀ w, loss h w = ⨆ k, ENNReal.ofReal (cap k w)))
    (K : ProfileKernel κ E W) (out : ℕ → Θ → ProbabilityMeasure W)
    (hout : ∀ h ∈ H, Tendsto (fun n => out n h) atTop
      (𝓝 (dpExpandingWindowOutputLaw K (input h)))) :
    dpExpandingWindowRisk κ K input loss H ≤
      liminf (fun n => finiteWindowSupRisk loss out H n) atTop := by
  refine iSup₂_le fun h hh => ?_
  obtain ⟨cap, hcont, hnn, hmono, hsup⟩ := hcap h
  have hpt := dpExpandingWindow_lintegral_le_liminf_of_caps hcont hnn hmono hsup
    (fun n => out n h) (dpExpandingWindowOutputLaw K (input h)) (hout h hh)
  have hpt' : dpExpandingWindowPointRisk κ K input loss h ≤
      liminf (fun n => ∫⁻ w, loss h w ∂(out n h : Measure W)) atTop := by
    simpa only [dpExpandingWindowPointRisk, dpExpandingWindowOutputLaw_coe] using hpt
  refine hpt'.trans ?_
  refine liminf_le_liminf (Eventually.of_forall fun n => ?_) (by isBoundedDefault)
    (by isBoundedDefault)
  change (∫⁻ w, loss h w ∂(out n h : Measure W)) ≤ finiteWindowSupRisk loss out H n
  exact le_iSup₂
    (f := fun h' (_ : h' ∈ H) => ∫⁻ w, loss h' w ∂(out n h' : Measure W)) h hh

/-- **Segment 5, closed.**  Taking the infimum over the whole profile class
`𝒦_κ^m(E_k) = ProfileKernel κ E W`: the value `upC(·;H)` is at most the
`liminf` of the stage-`n` worst-case risks, for the particular limiting kernel
`K` extracted in segment 2. -/
theorem finiteWindow_value_le_liminf_of_outputTendsto
    {κ : ℝ} (input : Θ → ProbabilityMeasure E) (loss : Θ → W → ℝ≥0∞) (H : Set Θ)
    (hcap : ∀ h : Θ, ∃ cap : ℕ → W → ℝ,
      (∀ k, Continuous (cap k)) ∧ (∀ k w, 0 ≤ cap k w) ∧
      (∀ k w, cap k w ≤ cap (k + 1) w) ∧
      (∀ w, loss h w = ⨆ k, ENNReal.ofReal (cap k w)))
    (K : ProfileKernel κ E W) (out : ℕ → Θ → ProbabilityMeasure W)
    (hout : ∀ h ∈ H, Tendsto (fun n => out n h) atTop
      (𝓝 (dpExpandingWindowOutputLaw K (input h)))) :
    dpExpandingWindowValue κ input loss H ≤
      liminf (fun n => finiteWindowSupRisk loss out H n) atTop :=
  (iInf_le (fun K' : ProfileKernel κ E W => dpExpandingWindowRisk κ K' input loss H) K).trans
    (finiteWindow_windowRisk_le_liminf_of_outputTendsto input loss H hcap K out hout)

/-- **Segments 2 + 4 + 5, with segment 2's extraction made explicit.**  Given a
stage-`n` family of output laws that converges weakly to `K` at every `h ∈ H`,
and the cap exhaustion of the loss on the compactified action space, the value
`upC(·;H)` is a lower bound for the `liminf` of the worst-case risks.

This reusable statement accepts `K` and convergence. The actual model
producer is `exists_countChannel_model_iid_output_onePoint_profile_subseq`
above; no independent output-limit assumption is needed at that entrance.  Segment 1 enters through the identification of `out` with the count
readout (or with the actual mechanism's law, by `finiteWindow_countReadout_risk_eq`). -/
theorem finiteWindow_value_le_liminf_of_extractedKernel
    {κ : ℝ} (input : Θ → ProbabilityMeasure E) (loss : Θ → W → ℝ≥0∞) (H : Set Θ)
    (hcap : ∀ h : Θ, ∃ cap : ℕ → W → ℝ,
      (∀ k, Continuous (cap k)) ∧ (∀ k w, 0 ≤ cap k w) ∧
      (∀ k w, cap k w ≤ cap (k + 1) w) ∧
      (∀ w, loss h w = ⨆ k, ENNReal.ofReal (cap k w)))
    (K : ProfileKernel κ E W) (out : ℕ → Θ → ProbabilityMeasure W)
    (hout : ∀ h ∈ H, Tendsto (fun n => out n h) atTop
      (𝓝 (dpExpandingWindowOutputLaw K (input h)))) :
    dpExpandingWindowValue κ input loss H ≤
      liminf (fun n => finiteWindowSupRisk loss out H n) atTop :=
  finiteWindow_value_le_liminf_of_outputTendsto input loss H hcap K out hout

end RiskClosure

/-! ## 4. Paper-shaped corollary at the quadratic loss on `OnePoint Z`

`upC` is stated in the manuscript for the action-side loss
`z ↦ ‖z − J h‖²_W` extended by `+∞` at the cemetery point of the one-point
compactification.  That is exactly `onePointSquaredLoss (target h)` with
`target = J`, and its cap exhaustion is
`dpExpandingWindow_onePointSquaredLoss_hasCaps`
(`PrivateStatistics/DPExpandingWindowConcrete.lean`). -/

section OnePoint

variable {Θ E Z : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
  [NormedAddCommGroup Z] [ProperSpace Z]
  [TopologicalSpace.MetrizableSpace (OnePoint Z)]

/-- **The paper-shaped window-risk lower bound**, conditional on the composed
weak convergence. Here `target : Θ → Z` is the manuscript’s `J`, `input`
is the Gaussian mixture `h ↦ √(1+λ)Bh + √λG_{π₀}`, and the loss is
`onePointSquaredLoss (target h)`: the value `‖z − J h‖²` at finite actions and
`+∞` at the cemetery point, which is literally the manuscript's
"lower-semicontinuous loss that equals `‖z−Jh‖²_W` at finite actions and `+∞` at
the cemetery point". The finite-action quadratic form
`z ↦ ENNReal.ofReal (‖z − target h‖²)` agrees with it by
`dpExpandingWindow_onePointSquaredLoss_emb`
(`PrivateStatistics/DPExpandingWindowConcrete.lean`), but the two `ℝ≥0∞`
functionals differ at the cemetery, so this corollary is stated with the
manuscript's loss.

The one-point metric is installed inside the proof by the project's recipe
(`metrizableSpaceMetric` + `replaceTopology`), so it agrees with the canonical
`OnePoint` topology by construction and no alignment hypothesis appears. -/
theorem finiteWindow_value_le_liminf_onePoint_of_outputTendsto
    {κ : ℝ} (target : Θ → Z) (input : Θ → ProbabilityMeasure E) (H : Set Θ)
    (K : ProfileKernel κ E (OnePoint Z)) (out : ℕ → Θ → ProbabilityMeasure (OnePoint Z))
    (hout : ∀ h ∈ H, Tendsto (fun n => out n h) atTop
      (𝓝 (dpExpandingWindowOutputLaw K (input h)))) :
    dpExpandingWindowValue κ input (fun h z => onePointSquaredLoss (target h) z) H ≤
      liminf (fun n => finiteWindowSupRisk
        (fun h z => onePointSquaredLoss (target h) z) out H n) atTop := by
  let m : MetricSpace (OnePoint Z) := TopologicalSpace.metrizableSpaceMetric (OnePoint Z)
  have htop : (inferInstance : TopologicalSpace (OnePoint Z)) =
      @UniformSpace.toTopologicalSpace (OnePoint Z)
        (@PseudoMetricSpace.toUniformSpace (OnePoint Z) m.toPseudoMetricSpace) := rfl
  letI : MetricSpace (OnePoint Z) := m.replaceTopology htop
  exact finiteWindow_value_le_liminf_of_outputTendsto input
    (fun h z => onePointSquaredLoss (target h) z) H
    (fun h => dpExpandingWindow_onePointSquaredLoss_hasCaps (target h)) K out hout

end OnePoint

/-! ## 5. The finite-window risk target

The actual model output convergence is constructed above. The full minimax
assembly still has to connect normalized moving targets, weighted risk
closure, and a subsequence attaining the original risk liminf. The definition
below records the desired risk inequality, not an unproved theorem.
-/

section Target

variable {Θ E W : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
  [PseudoMetricSpace W] [MeasurableSpace W] [BorelSpace W] [CompactSpace W]

/-- **The manuscript's `eq:finite-window-risk-lower-bound`, as a target.**

`finiteWindowLowerBoundTarget κ input loss H out` is the assertion

```
upC(π₀,B,J;W;H) ≤ liminf_n sup_{h∈H} (risk of the stage-n output law at h)
```

for the given stage-`n` output laws `out`. This definition is not a proof.
The common actual Gaussian-mixture limit is supplied by
`exists_countChannel_model_iid_output_onePoint_profile_subseq`; the generic
risk lemmas above consume output convergence. The concrete moving-target weighted minimax lower bound is proved below by
`countChannelModel_minimax_liminf_ge`; this generic definition itself does not
assert that arbitrary supplied output laws come from private estimators. -/
def finiteWindowLowerBoundTarget {κ : ℝ} (input : Θ → ProbabilityMeasure E)
    (loss : Θ → W → ℝ≥0∞) (H : Set Θ) (out : ℕ → Θ → ProbabilityMeasure W) : Prop :=
  dpExpandingWindowValue κ input loss H ≤
    liminf (fun n => finiteWindowSupRisk loss out H n) atTop

end Target

end FormalDP

namespace FormalDP

/-- The actual common count-output limit retains the normalized quadratic risk
of a differentiable target. One restored real-valued profile kernel serves all
local directions, including directions with infinite limiting risk. -/
theorem exists_countChannel_model_profile_risk_subseq
    {p d a : ℕ} (q : E p → CategoricalParameter d) (θ₀ : E p) (B : E p →L[ℝ] E d)
    (hq : HasFDerivAt (fun θ => (q θ).val) B θ₀)
    (ψ : E p → E a) (J : E p →L[ℝ] E a) (hψ : HasFDerivAt ψ J θ₀)
    (W : E a →L[ℝ] E a) (hW : PositiveDefinite W)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {lam κ : ℝ} (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam))
    (hk : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (M : ∀ n, EstimatorKernel (Option (Fin d)) n a)
    (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (v : ℕ → ℕ) (hv : StrictMono v) :
    ∃ u : ℕ → ℕ, StrictMono u ∧
      ∃ K : ProfileKernel κ (CountChannelCentered (Option (Fin d))) (E a),
        ∀ h : E p,
          dpExpandingWindowPointRisk κ K
            (fun h => (countStateLimitLaw (categoricalCountCovarianceFactor (q θ₀))
              lam (Real.sqrt (1 + lam)) (B h)).map
                countStateCenteredEmbedding_measurable.aemeasurable)
            (fun h z => quadraticLoss W (J h) z) h ≤
          liminf (fun n => ENNReal.ofReal ((dpSigmaSq (v (u n))
            (ε (v (u n))) (δ (v (u n))))⁻¹) *
            quadraticRisk (M (v (u n)))
              (iidLaw (categoricalLaw (q (θ₀ + Real.sqrt (dpSigmaSq (v (u n))
                (ε (v (u n))) (δ (v (u n)))) • h))) (v (u n))) W
              (ψ (θ₀ + Real.sqrt (dpSigmaSq (v (u n))
                (ε (v (u n))) (δ (v (u n)))) • h))) atTop := by
  let σ := fun n => Real.sqrt (dpSigmaSq n (ε n) (δ n))
  have hσ : Tendsto σ atTop (𝓝 0) := by
    simpa only [σ, Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp
        (dpSigmaSq_tendsto_zero_of_tau_atTop ε δ hτ)
  have hσpos : ∀ᶠ n in atTop, 0 < σ n := by
    filter_upwards [eventually_gt_atTop (0 : ℕ),
      dpGamma_eventually_ne_zero_of_dpTau_tendsto_atTop ε δ hε hδ hτ] with n hn hγn
    exact Real.sqrt_pos.mpr (dpSigmaSq_pos_of_pos hn (hε n) (hδ n) hγn)
  have hinv : Tendsto (fun n => (σ n)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hσ, hσpos⟩)
  obtain ⟨u, hu, Kc, hKc⟩ := exists_countChannel_model_iid_output_onePoint_profile_subseq
    q θ₀ B hq ε δ hε hδ hτ hlam hk M hM
    (fun n => centeredScaledReadout (ψ θ₀) (σ n)⁻¹)
    (fun n => centeredScaledReadout_measurable (ψ θ₀) (σ n)⁻¹) v hv
  let K := Kc.postprocess (onePointRestore (0 : E a)) (measurable_onePointRestore 0)
  let N := fun n => v (u n)
  have hN : Tendsto N atTop atTop := (hv.comp hu).tendsto_atTop
  refine ⟨u, hu, K, fun h => ?_⟩
  let input := (countStateLimitLaw (categoricalCountCovarianceFactor (q θ₀))
    lam (Real.sqrt (1 + lam)) (B h)).map countStateCenteredEmbedding_measurable.aemeasurable
  let P : ℕ → ProbabilityMeasure (Option (Fin d)) := fun n =>
    ⟨categoricalLaw (q (θ₀ + σ (N n) • h)), inferInstance⟩
  have hr := normalized_iid_quadraticRisk_liminf_of_compactified_output_indexed
    N (fun n => M (N n)) P ψ J θ₀ h hψ (fun n => (σ (N n))⁻¹)
    (hinv.comp hN) hW (kernelOutputProbabilityMeasure Kc.kernel input) 0
    (by simpa [P, N, σ, iidOutputLaw, input] using hKc h)
  have hleft : dpExpandingWindowPointRisk κ K
      (fun h => (countStateLimitLaw (categoricalCountCovarianceFactor (q θ₀))
        lam (Real.sqrt (1 + lam)) (B h)).map
          countStateCenteredEmbedding_measurable.aemeasurable)
      (fun h z => quadraticLoss W (J h) z) h =
      ∫⁻ z, quadraticLoss W (J h) z ∂
        (kernelOutputProbabilityMeasure Kc.kernel input : Measure (OnePoint (E a))).map
          (onePointRestore 0) := by
    change (∫⁻ z, quadraticLoss W (J h) z ∂
      (input : Measure _).bind (Kc.kernel.map (onePointRestore 0))) = _
    rw [dpExpandingWindow_bind_map _ _ _ (measurable_onePointRestore 0)]
    rfl
  rw [hleft]
  refine hr.trans_eq (liminf_congr ?_)
  filter_upwards [hN.eventually hσpos] with n hn
  have hsquare : σ (N n) ^ 2 = dpSigmaSq (N n) (ε (N n)) (δ (N n)) := by
    exact Real.sq_sqrt ((Real.sqrt_pos.mp hn).le)
  simp only [inv_inv, inv_pow, hsquare]
  rfl

/-- A finite-window Gaussian profile value bounds every sequence of globally
private categorical estimators on any parameter sets eventually containing
each local direction of the window. No compactness of the window is needed
for this lower bound. -/
theorem countChannelModel_value_le_sequence_liminf
    {p d a : ℕ} (q : E p → CategoricalParameter d) (θ₀ : E p) (B : E p →L[ℝ] E d)
    (hq : HasFDerivAt (fun θ => (q θ).val) B θ₀)
    (ψ : E p → E a) (J : E p →L[ℝ] E a) (hψ : HasFDerivAt ψ J θ₀)
    (W : E a →L[ℝ] E a) (hW : PositiveDefinite W)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {lam κ : ℝ} (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam))
    (hk : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (M : ∀ n, EstimatorKernel (Option (Fin d)) n a)
    (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (H : Set (E p)) (T : ℕ → Set (E p))
    (hT : ∀ h ∈ H, ∀ᶠ n in atTop,
      θ₀ + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h ∈ T n) :
    dpExpandingWindowValue κ
      (fun h => (countStateLimitLaw (categoricalCountCovarianceFactor (q θ₀))
        lam (Real.sqrt (1 + lam)) (B h)).map
          countStateCenteredEmbedding_measurable.aemeasurable)
      (fun h z => quadraticLoss W (J h) z) H ≤
    liminf (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
      worstCaseQuadraticRisk (fun θ => categoricalLaw (q θ)) ψ (M n) W (T n)) atTop := by
  let risk := fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
    worstCaseQuadraticRisk (fun θ => categoricalLaw (q θ)) ψ (M n) W (T n)
  obtain ⟨v₀, hvlim₀, hv₀⟩ := exists_seq_tendsto_liminf
    (u := risk) (f := atTop) (by isBoundedDefault) (by isBoundedDefault)
  obtain ⟨w, hw, hvw⟩ := strictMono_subseq_of_tendsto_atTop hv₀
  let v := v₀ ∘ w
  have hv : StrictMono v := hvw
  have hvlim : Tendsto (risk ∘ v) atTop (𝓝 (liminf risk atTop)) :=
    hvlim₀.comp hw.tendsto_atTop
  obtain ⟨u, hu, K, hK⟩ := exists_countChannel_model_profile_risk_subseq
    q θ₀ B hq ψ J hψ W hW ε δ hε hδ hτ hlam hk M hM v hv
  refine (iInf_le (fun K => dpExpandingWindowRisk κ K _ _ H) K).trans ?_
  refine iSup_le fun h => iSup_le fun hh => (hK h).trans ?_
  have hmem := (hv.comp hu).tendsto_atTop.eventually (hT h hh)
  have hle : ∀ᶠ n in atTop,
      ENNReal.ofReal ((dpSigmaSq (v (u n)) (ε (v (u n))) (δ (v (u n))))⁻¹) *
        quadraticRisk (M (v (u n)))
          (iidLaw (categoricalLaw (q (θ₀ + Real.sqrt (dpSigmaSq (v (u n))
            (ε (v (u n))) (δ (v (u n)))) • h))) (v (u n))) W
          (ψ (θ₀ + Real.sqrt (dpSigmaSq (v (u n))
            (ε (v (u n))) (δ (v (u n)))) • h)) ≤ risk (v (u n)) := by
    filter_upwards [hmem] with n hn
    exact mul_le_mul_right (le_worstCaseQuadraticRisk
      (fun θ => categoricalLaw (q θ)) ψ (M (v (u n))) W (T (v (u n))) _ hn) _
  exact (liminf_le_liminf hle (by isBoundedDefault) (by isBoundedDefault)).trans_eq
    (hvlim.comp hu.tendsto_atTop).liminf_eq

/-- The finite-window lower bound takes the infimum over all original-budget,
globally private estimators, retaining the actual nonlinear target. -/
theorem countChannelModel_minimax_liminf_ge
    {p d a : ℕ} (q : E p → CategoricalParameter d) (θ₀ : E p) (B : E p →L[ℝ] E d)
    (hq : HasFDerivAt (fun θ => (q θ).val) B θ₀)
    (ψ : E p → E a) (J : E p →L[ℝ] E a) (hψ : HasFDerivAt ψ J θ₀)
    (W : E a →L[ℝ] E a) (hW : PositiveDefinite W)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {lam κ : ℝ} (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam))
    (hk : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ)) (H : Set (E p)) :
    dpExpandingWindowValue κ
      (fun h => (countStateLimitLaw (categoricalCountCovarianceFactor (q θ₀))
        lam (Real.sqrt (1 + lam)) (B h)).map
          countStateCenteredEmbedding_measurable.aemeasurable)
      (fun h z => quadraticLoss W (J h) z) H ≤
    liminf (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
      approxDPMinimaxRisk (fun θ => categoricalLaw (q θ)) ψ n (ε n) (δ n) W
        ((fun h => θ₀ + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) '' H)) atTop := by
  apply (approxDPMinimax_liminf_iff_sequences (fun θ => categoricalLaw (q θ)) ψ
    ε δ hε hδ W _ (fun n => (dpSigmaSq n (ε n) (δ n))⁻¹) _).mpr
  intro M
  exact countChannelModel_value_le_sequence_liminf q θ₀ B hq ψ J hψ W hW
    ε δ hε hδ hτ hlam hk (fun n => (M n).val) (fun n => (M n).property) H _
    (fun h hh => Eventually.of_forall fun _ => ⟨h, hh, rfl⟩)

end FormalDP

namespace FormalDP

/-- Fixed-target form of the actual finite-window lower bound. The estimators
may already include sample-dependent centering and projection; no relation
between their readouts and the target map is imposed. This is the form used by
fixed-partition reconstruction before its moving-target comparison. -/
theorem countChannelModel_fixedTarget_value_le_sequence_liminf
    {p d a : ℕ} (q : E p → CategoricalParameter d) (θ₀ : E p) (B : E p →L[ℝ] E d)
    (hq : HasFDerivAt (fun θ => (q θ).val) B θ₀)
    (J : E p → E a) (W : E a →L[ℝ] E a) (hW : PositiveDefinite W)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {lam κ : ℝ} (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam))
    (hk : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (M : ∀ n, EstimatorKernel (Option (Fin d)) n a)
    (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n)) (H : Set (E p)) :
    dpExpandingWindowValue κ
      (fun h => (countStateLimitLaw (categoricalCountCovarianceFactor (q θ₀))
        lam (Real.sqrt (1 + lam)) (B h)).map
          countStateCenteredEmbedding_measurable.aemeasurable)
      (fun h z => quadraticLoss W (J h) z) H ≤
    liminf (fun n => ⨆ h ∈ H, quadraticRisk (M n)
      (iidLaw (categoricalLaw (q (θ₀ + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h))) n)
      W (J h)) atTop := by
  let risk := fun n => ⨆ h ∈ H, quadraticRisk (M n)
    (iidLaw (categoricalLaw (q (θ₀ + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h))) n)
    W (J h)
  obtain ⟨v₀, hvlim₀, hv₀⟩ := exists_seq_tendsto_liminf
    (u := risk) (f := atTop) (by isBoundedDefault) (by isBoundedDefault)
  obtain ⟨w, hw, hvw⟩ := strictMono_subseq_of_tendsto_atTop hv₀
  let v := v₀ ∘ w
  have hv : StrictMono v := hvw
  have hvlim : Tendsto (risk ∘ v) atTop (𝓝 (liminf risk atTop)) :=
    hvlim₀.comp hw.tendsto_atTop
  obtain ⟨u, hu, Kc, hKc⟩ := exists_countChannel_model_iid_output_onePoint_profile_subseq
    q θ₀ B hq ε δ hε hδ hτ hlam hk M hM (fun _ => id) (fun _ => measurable_id) v hv
  let K := Kc.postprocess (onePointRestore (0 : E a)) (measurable_onePointRestore 0)
  refine (iInf_le (fun K => dpExpandingWindowRisk κ K _ _ H) K).trans ?_
  refine iSup_le fun h => iSup_le fun hh => ?_
  let input := (countStateLimitLaw (categoricalCountCovarianceFactor (q θ₀))
    lam (Real.sqrt (1 + lam)) (B h)).map countStateCenteredEmbedding_measurable.aemeasurable
  let P : ℕ → ProbabilityMeasure (E a) := fun n =>
    ⟨iidOutputLaw (M (v (u n)))
      (categoricalLaw (q (θ₀ + Real.sqrt (dpSigmaSq (v (u n))
        (ε (v (u n))) (δ (v (u n)))) • h))), inferInstance⟩
  have hr := onePointRestore_quadraticRisk_le_liminf_moving_target hW P
    (kernelOutputProbabilityMeasure Kc.kernel input)
    (by simpa [P, input, iidOutputLaw, Mechanism.postprocess_id] using hKc h)
    (fun _ => J h) (J h) 0 tendsto_const_nhds
  have hleft : dpExpandingWindowPointRisk κ K
      (fun h => (countStateLimitLaw (categoricalCountCovarianceFactor (q θ₀))
        lam (Real.sqrt (1 + lam)) (B h)).map
          countStateCenteredEmbedding_measurable.aemeasurable)
      (fun h z => quadraticLoss W (J h) z) h =
      ∫⁻ z, quadraticLoss W (J h) z ∂
        (kernelOutputProbabilityMeasure Kc.kernel input : Measure (OnePoint (E a))).map
          (onePointRestore 0) := by
    change (∫⁻ z, quadraticLoss W (J h) z ∂
      (input : Measure _).bind (Kc.kernel.map (onePointRestore 0))) = _
    rw [dpExpandingWindow_bind_map _ _ _ (measurable_onePointRestore 0)]
    rfl
  rw [hleft]
  apply hr.trans
  have hle : ∀ᶠ n in atTop,
      (∫⁻ z, quadraticLoss W (J h) z ∂(P n : Measure (E a))) ≤ risk (v (u n)) := by
    filter_upwards [] with n
    change (∫⁻ z, quadraticLoss W (J h) z ∂iidOutputLaw (M (v (u n))) _) ≤ _
    rw [← mechanismRisk_iidOutputLaw _ _ _ (measurable_quadraticLoss W (J h))]
    exact le_iSup₂_of_le h hh le_rfl
  exact (liminf_le_liminf hle (by isBoundedDefault) (by isBoundedDefault)).trans_eq
    (hvlim.comp hu.tendsto_atTop).liminf_eq

end FormalDP
