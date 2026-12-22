import FormalDP.Papers.PreciseEfficiency.Geometry.Unified.Projective
import FormalDP.PrivateStatistics.Risk.PartitionProfile
import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.FiniteSamplingEfficiency
import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.CountProfileRiskMoving
import FormalDP.PrivateStatistics.Risk.ApproximateDP
import FormalDP.Privacy.ApproximateDPInfiniteConstruction

/-!
# Papers / PreciseEfficiency / Efficiency / DP / Projective

This file assembles the order of limits used by the DP projective-efficiency
argument.  Finite-stage candidate values, lower bounds for arbitrary private
sequences, and upper bounds for one attaining sequence are separate inputs.
The file does not construct a projective-limit kernel, a refining family of
partitions, or the finite-stage risk estimates themselves.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace FormalDP

/-! ## The finite-stage projective candidate -/

/-- The order-theoretic value obtained by first taking the finite-stage
infimum at each finite radius and then taking the supremum over radii.

The index `j` is an explicit finite-stage approximation family supplied by a
caller.  It may encode a refining sequence of finite partitions, but no such
sequence or its limiting experiment is constructed by this definition. -/
def dpProjectiveCandidate (stage : ℝ≥0 → ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ R : ℝ≥0, ⨅ j : ℕ, stage R j

/-! The finite-radius supremum is countably cofinal once the optimized
    stage value is monotone in the radius.  This is the order-theoretic form
    used by a diagonal construction; no regularity of the stage family is
    inferred. -/

/-- Reduce the projective radius supremum to natural radii under monotonicity.

The hypothesis concerns the already optimized finite-stage value, so it does
not require the individual partition stages to be monotone. -/
theorem dpProjectiveCandidate_eq_nat_iSup_of_monotone
    (stage : ℝ≥0 → ℕ → ℝ≥0∞)
    (hmono : Monotone (fun R : ℝ≥0 => ⨅ j : ℕ, stage R j)) :
    dpProjectiveCandidate stage =
      ⨆ n : ℕ, ⨅ j : ℕ, stage (n : ℝ≥0) j := by
  apply le_antisymm
  · unfold dpProjectiveCandidate
    apply iSup_le
    intro R
    obtain ⟨n, hn⟩ := exists_nat_ge R
    exact le_iSup_of_le n (hmono hn)
  · apply iSup_le
    intro n
    exact le_iSup_of_le (n : ℝ≥0) le_rfl

/-- Each finite-stage value dominates the finite-stage infimum at the same
radius. -/
theorem dpProjectiveFiniteStageInf_le
    (stage : ℝ≥0 → ℕ → ℝ≥0∞) (R : ℝ≥0) (j : ℕ) :
    (⨅ k : ℕ, stage R k) ≤ stage R j := by
  exact iInf_le (fun k : ℕ => stage R k) j

/-- A decreasing finite-stage family converges to the finite-stage infimum.
This is the order-theoretic part of a refinement argument; the measurable
refinement and all risk-transfer hypotheses remain with the caller. -/
theorem dpProjectiveFiniteStageInf_tendsto_of_antitone
    (stage : ℝ≥0 → ℕ → ℝ≥0∞) (R : ℝ≥0)
    (hstage : Antitone (stage R)) :
    Tendsto (stage R) atTop (𝓝 (⨅ j : ℕ, stage R j)) := by
  exact tendsto_atTop_iInf hstage

/-- If every finite-stage value is a lower bound for a normalized risk
liminf, then the projective candidate has the same lower bound.  The
supremum over finite radii and the finite-stage infimum remain in the
manuscript order. -/
theorem dpProjectiveCandidate_le_liminf_of_finite_stage_lower
    (stage : ℝ≥0 → ℕ → ℝ≥0∞) (risk : ℕ → ℝ≥0∞)
    (hstage : ∀ R j, stage R j ≤ liminf risk atTop) :
    dpProjectiveCandidate stage ≤ liminf risk atTop := by
  unfold dpProjectiveCandidate
  apply iSup_le
  intro R
  exact (iInf_le_of_le 0 (hstage R 0))

/-- The finite-stage lower-bound bridge only needs eventual comparison in the
sample-size index.  This is the form used when a fixed partition estimate is
proved after discarding finitely many sample sizes. -/
theorem dpProjectiveCandidate_le_liminf_of_eventual_finite_stage_lower
    (stage : ℝ≥0 → ℕ → ℝ≥0∞) (risk : ℕ → ℝ≥0∞)
    (hstage : ∀ R j, ∀ᶠ n in atTop, stage R j ≤ risk n) :
    dpProjectiveCandidate stage ≤ liminf risk atTop := by
  apply dpProjectiveCandidate_le_liminf_of_finite_stage_lower stage risk
  intro R j
  have h := liminf_le_liminf (hstage R j)
    (by isBoundedDefault) (by isBoundedDefault)
  simpa only [liminf_const] using h

/-- The same lower-bound bridge when each radius has already been reduced to
its finite-stage infimum. -/
theorem dpProjectiveCandidate_le_liminf_of_radius_lower
    (stage : ℝ≥0 → ℕ → ℝ≥0∞) (risk : ℕ → ℝ≥0∞)
    (hradius : ∀ R, (⨅ j : ℕ, stage R j) ≤ liminf risk atTop) :
    dpProjectiveCandidate stage ≤ liminf risk atTop := by
  unfold dpProjectiveCandidate
  exact iSup_le hradius

/-! ### Fixed finite-partition lower-bound input -/

/-- A fixed finite partition supplies the finite-stage lower-bound input to a
projective candidate once the finite readout laws have an explicit TV limit.
The stage values are represented by the real-valued risk embedded with
`ENNReal.ofReal`; this keeps the bounded-loss hypothesis and the finite-stage
risk bridge visible.  No refining partition, projective kernel, or common
limit experiment is inferred by this theorem. -/
theorem dpProjectiveCandidate_le_liminf_of_fixedPartitionProfileRisk
    {X E Z : Type*} [MeasurableSpace X] [MeasurableSpace E]
    [PseudoMetricSpace E] [MeasurableSpace Z]
    (stage : ℝ≥0 → ℕ → ℝ≥0∞) (risk : ℕ → ℝ≥0∞)
    {κ : ℝ} (K : ProfileKernel κ E Z)
    (P : ℝ≥0 → ℕ → ℕ → Measure X)
    (P_lim : ℝ≥0 → ℕ → Measure X)
    [∀ R j n, IsProbabilityMeasure (P R j n)]
    [∀ R j, IsProbabilityMeasure (P_lim R j)]
    {k : ℕ} (f : X → Option (Fin k)) (hf : Measurable f)
    (q : Option (Fin k) → E) (hq : Measurable q)
    (loss : Z → ℝ≥0∞) (hloss : Measurable loss)
    (B : NNReal) (hB : ∀ z, loss z ≤ B)
    (hTV : ∀ R j, Tendsto
      (fun n => probabilityTV (P R j n) (P_lim R j))
      atTop (𝓝 0))
    (hstage : ∀ R j, stage R j ≤ ENNReal.ofReal
      (fixedPartitionProfileRisk K (P_lim R j) f q loss).toReal)
    (hbridge : ∀ R j, ∀ᶠ n in atTop,
      ENNReal.ofReal
          (fixedPartitionProfileRisk K (P R j n) f q loss).toReal ≤ risk n) :
    dpProjectiveCandidate stage ≤ liminf risk atTop := by
  apply dpProjectiveCandidate_le_liminf_of_finite_stage_lower stage risk
  intro R j
  have hreal := fixedPartitionProfileRisk_toReal_tendsto_of_partitionTV
    K (fun n => P R j n) (P_lim R j) f hf q hq loss hloss B hB (hTV R j)
  have hprofile : Tendsto
      (fun n => ENNReal.ofReal
        (fixedPartitionProfileRisk K (P R j n) f q loss).toReal)
      atTop (𝓝 (ENNReal.ofReal
        (fixedPartitionProfileRisk K (P_lim R j) f q loss).toReal)) := by
    exact ENNReal.tendsto_ofReal hreal
  calc
    stage R j ≤ ENNReal.ofReal
        (fixedPartitionProfileRisk K (P_lim R j) f q loss).toReal := hstage R j
    _ = liminf
        (fun n => ENNReal.ofReal
          (fixedPartitionProfileRisk K (P R j n) f q loss).toReal) atTop :=
      hprofile.liminf_eq.symm
    _ ≤ liminf risk atTop :=
      liminf_le_liminf (hbridge R j) (by isBoundedDefault) (by isBoundedDefault)

/-! The preceding wrapper uses one fixed profile kernel.  In a projective
    approximation the privacy parameter and the finite-stage readout law may
    both vary with the sample size, so the corresponding stage-wise bridge is
    stated separately rather than hiding that variation in a limit claim. -/

/-- A projective candidate lower bound with stage-wise varying profile kernels.

For each radius and finite partition index, the complete readout output laws
are assumed to converge in probability-TV to the displayed limiting readout
law.  The bounded-loss risk transfer then supplies the finite-stage lower
bound, while `hbridge` connects that stage risk to the actual sequence.  No
kernel continuity, refining partition, or projective-limit construction is
inferred by this theorem. -/
theorem dpProjectiveCandidate_le_liminf_of_varying_fixedPartitionProfileRisk
    {X E Z : Type*} [MeasurableSpace X] [MeasurableSpace E]
    [PseudoMetricSpace E] [MeasurableSpace Z]
    (stage : ℝ≥0 → ℕ → ℝ≥0∞) (risk : ℕ → ℝ≥0∞)
    (κ : ℝ≥0 → ℕ → ℕ → ℝ) (κ_lim : ℝ≥0 → ℕ → ℝ)
    (K : ∀ R j n, ProfileKernel (κ R j n) E Z)
    (K_lim : ∀ R j, ProfileKernel (κ_lim R j) E Z)
    (P : ℝ≥0 → ℕ → ℕ → Measure X)
    (P_lim : ℝ≥0 → ℕ → Measure X)
    [∀ R j n, IsProbabilityMeasure (P R j n)]
    [∀ R j, IsProbabilityMeasure (P_lim R j)]
    {k : ℕ} (f : X → Option (Fin k)) (hf : Measurable f)
    (q : Option (Fin k) → E) (hq : Measurable q)
    [∀ R j n, IsProbabilityMeasure
      ((((P R j n).map f).map q).bind (K R j n).kernel)]
    [∀ R j, IsProbabilityMeasure
      ((((P_lim R j).map f).map q).bind (K_lim R j).kernel)]
    (loss : Z → ℝ≥0∞) (hloss : Measurable loss)
    (B : NNReal) (hB : ∀ z, loss z ≤ B)
    (hTV : ∀ R j, Tendsto
      (fun n => probabilityTV
        ((((P R j n).map f).map q).bind (K R j n).kernel)
          ((((P_lim R j).map f).map q).bind (K_lim R j).kernel))
      atTop (𝓝 0))
    (hstage : ∀ R j, stage R j ≤ ENNReal.ofReal
      (fixedPartitionProfileRisk (K_lim R j) (P_lim R j) f q loss).toReal)
    (hbridge : ∀ R j, ∀ᶠ n in atTop,
      ENNReal.ofReal
          (fixedPartitionProfileRiskVaryingSequence
            (fun n => K R j n) (fun n => P R j n) f q loss n).toReal ≤ risk n) :
    dpProjectiveCandidate stage ≤ liminf risk atTop := by
  apply dpProjectiveCandidate_le_liminf_of_finite_stage_lower stage risk
  intro R j
  have hreal :=
    fixedPartitionProfileRiskVaryingSequence_toReal_tendsto_of_output_probabilityTV
      (fun n => K R j n) (K_lim R j) (fun n => P R j n) (P_lim R j)
      f hf q hq loss hloss B hB (hTV R j)
  have hprofile : Tendsto
      (fun n => ENNReal.ofReal
        (fixedPartitionProfileRiskVaryingSequence
          (fun n => K R j n) (fun n => P R j n) f q loss n).toReal)
      atTop (𝓝 (ENNReal.ofReal
        (fixedPartitionProfileRisk (K_lim R j) (P_lim R j) f q loss).toReal)) := by
    exact ENNReal.tendsto_ofReal hreal
  calc
    stage R j ≤ ENNReal.ofReal
        (fixedPartitionProfileRisk (K_lim R j) (P_lim R j) f q loss).toReal :=
      hstage R j
    _ = liminf
        (fun n => ENNReal.ofReal
          (fixedPartitionProfileRiskVaryingSequence
            (fun n => K R j n) (fun n => P R j n) f q loss n).toReal) atTop :=
      hprofile.liminf_eq.symm
    _ ≤ liminf risk atTop :=
      liminf_le_liminf (hbridge R j) (by isBoundedDefault) (by isBoundedDefault)

/-! ### Sampling endpoint as a projective lower-bound input -/

/-- A finite-stage projective candidate can be compared directly with a
sampling-profile sequence.  The decomposition and its two limits first give
the limiting scaled profile risk; the explicit pointwise risk bridge then
transfers that lower bound to the actual risk sequence before the projective
supremum/infimum is taken.  In particular, this theorem does not identify a
finite-stage value with a minimax value or construct a projective experiment:
those statements remain in `hstage` and `hRisk`. -/
theorem dpProjectiveCandidate_le_liminf_of_sampling_profileRisk
    {d : ℕ} {Z : Type*} [MeasurableSpace Z] [PseudoMetricSpace Z] [BorelSpace Z]
    (stage : ℝ≥0 → ℕ → ℝ≥0∞) (risk : ℕ → ℝ≥0∞)
    (q : CategoricalParameter d)
    {κ : ℕ → ℝ} (K : ∀ n, ProfileKernel (κ n) (E d) Z)
    (loss : Z → ℝ≥0∞)
    (a sampling noise : ℕ → ℝ) (Cs Cn : ℝ)
    (hstage : ∀ R j, stage R j ≤ ENNReal.ofReal (Cs + Cn))
    (hdecomp : ∀ n : ℕ,
      a n * (profileRisk (K n) (normalizedCategoricalCountLaw q n)
        loss).toReal = sampling n + noise n)
    (hsampling : Tendsto sampling atTop (𝓝 Cs))
    (hnoise : Tendsto noise atTop (𝓝 Cn))
    (hRisk : ∀ n,
      ENNReal.ofReal
          (a n * (profileRisk (K n) (normalizedCategoricalCountLaw q n)
            loss).toReal) ≤ risk n) :
    dpProjectiveCandidate stage ≤ liminf risk atTop := by
  have hreal :=
    CategoricalCountProfile.Varying.profileRisk_tendsto_of_sampling_noise
      q K loss a sampling noise Cs Cn hdecomp hsampling hnoise
  have hprofile : Tendsto
      (fun n : ℕ => ENNReal.ofReal
        (a n * (profileRisk (K n) (normalizedCategoricalCountLaw q n)
          loss).toReal)) atTop (𝓝 (ENNReal.ofReal (Cs + Cn))) := by
    exact ENNReal.tendsto_ofReal hreal
  apply dpProjectiveCandidate_le_liminf_of_finite_stage_lower stage risk
  intro R j
  calc
    stage R j ≤ ENNReal.ofReal (Cs + Cn) := hstage R j
    _ = liminf (fun n : ℕ => ENNReal.ofReal
        (a n * (profileRisk (K n) (normalizedCategoricalCountLaw q n)
          loss).toReal)) atTop := hprofile.liminf_eq.symm
    _ ≤ liminf risk atTop :=
      liminf_le_liminf (Filter.Eventually.of_forall hRisk)
        (by isBoundedDefault) (by isBoundedDefault)

/-! The same finite-stage lower-bound bridge with a categorical law that varies
with the sample size.  The varying count law and profile kernel are kept
visible in the sampling/noise decomposition; no CLT or projective experiment
is inferred by this order-theoretic wrapper. -/

/-- A varying categorical count law supplies a finite-stage projective lower
bound once its scaled profile risk has an explicit sampling/noise limit.  The
finite-stage comparison remains an input, so this theorem does not identify a
projective candidate with a minimax value or construct a limiting kernel. -/
theorem dpProjectiveCandidate_le_liminf_of_varying_categorical_sampling_profileRisk
    {d : ℕ} {Z : Type*} [MeasurableSpace Z] [PseudoMetricSpace Z] [BorelSpace Z]
    (stage : ℝ≥0 → ℕ → ℝ≥0∞) (risk : ℕ → ℝ≥0∞)
    (q : ℕ → CategoricalParameter d)
    {κ : ℕ → ℝ} (K : ∀ n, ProfileKernel (κ n) (E d) Z)
    (loss : Z → ℝ≥0∞)
    (a sampling noise : ℕ → ℝ) (Cs Cn : ℝ)
    (hstage : ∀ R j, stage R j ≤ ENNReal.ofReal (Cs + Cn))
    (hdecomp : ∀ n : ℕ,
      a n * (profileRisk (K n) (normalizedCategoricalCountLawVarying q n)
        loss).toReal = sampling n + noise n)
    (hsampling : Tendsto sampling atTop (𝓝 Cs))
    (hnoise : Tendsto noise atTop (𝓝 Cn))
    (hRisk : ∀ n,
      ENNReal.ofReal
          (a n * (profileRisk (K n) (normalizedCategoricalCountLawVarying q n)
            loss).toReal) ≤ risk n) :
    dpProjectiveCandidate stage ≤ liminf risk atTop := by
  have hreal : Tendsto
      (fun n : ℕ =>
        a n * (profileRisk (K n) (normalizedCategoricalCountLawVarying q n)
          loss).toReal) atTop (𝓝 (Cs + Cn)) := by
    have hsum : Tendsto (fun n => sampling n + noise n) atTop (𝓝 (Cs + Cn)) :=
      hsampling.add hnoise
    apply hsum.congr'
    filter_upwards [] with n
    exact (hdecomp n).symm
  have hprofile : Tendsto
      (fun n : ℕ => ENNReal.ofReal
        (a n * (profileRisk (K n) (normalizedCategoricalCountLawVarying q n)
          loss).toReal)) atTop (𝓝 (ENNReal.ofReal (Cs + Cn))) := by
    exact ENNReal.tendsto_ofReal hreal
  apply dpProjectiveCandidate_le_liminf_of_finite_stage_lower stage risk
  intro R j
  calc
    stage R j ≤ ENNReal.ofReal (Cs + Cn) := hstage R j
    _ = liminf (fun n : ℕ => ENNReal.ofReal
        (a n * (profileRisk (K n) (normalizedCategoricalCountLawVarying q n)
          loss).toReal)) atTop := hprofile.liminf_eq.symm
    _ ≤ liminf risk atTop :=
      liminf_le_liminf (Filter.Eventually.of_forall hRisk)
        (by isBoundedDefault) (by isBoundedDefault)

/-- A finite-stage attaining upper sequence controls the risk limsup once its
own limit is the projective candidate. -/
theorem dpProjective_limsup_le_of_attaining_sequence
    (risk upper : ℕ → ℝ≥0∞) (C : ℝ≥0∞)
    (hRisk : ∀ n, risk n ≤ upper n)
    (hupper : Tendsto upper atTop (𝓝 C)) :
    limsup risk atTop ≤ C := by
  apply (limsup_le_limsup (Filter.Eventually.of_forall hRisk)
      (by isBoundedDefault) (by isBoundedDefault)).trans
  exact le_of_eq hupper.limsup_eq

/-- The abstract projective-efficiency assembly: a lower bound for every
finite-stage candidate and an upper bound supplied by one attaining sequence
force convergence of the normalized risk. -/
theorem dpProjective_risk_tendsto_of_finite_stage_bounds
    (stage : ℝ≥0 → ℕ → ℝ≥0∞) (risk upper : ℕ → ℝ≥0∞)
    (hstage : ∀ R j, stage R j ≤ liminf risk atTop)
    (hRisk : ∀ n, risk n ≤ upper n)
    (hupper : Tendsto upper atTop (𝓝 (dpProjectiveCandidate stage))) :
    Tendsto risk atTop (𝓝 (dpProjectiveCandidate stage)) := by
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
    (by isBoundedDefault) (by isBoundedDefault)
  · exact dpProjectiveCandidate_le_liminf_of_finite_stage_lower stage risk hstage
  · exact dpProjective_limsup_le_of_attaining_sequence risk upper
      (dpProjectiveCandidate stage) hRisk hupper

/-! ## Approximate-DP risk specialization -/

/-- Normalized approximate-DP minimax risk used by the projective sequence
interface.  The scale, budget sequence, parameter windows, and candidate
values are all arguments, so this abbreviation does not hide any regime
assumption. -/
def approxDPProjectiveNormalizedRisk
    {X Θ : Type*} [MeasurableSpace X]
    {p : ℕ} (P : Θ → Measure X) (target : Θ → E p)
    (ε δ : ℕ → ℝ) (W : E p →L[ℝ] E p) (T : ℕ → Set Θ)
    (a : ℕ → ℝ) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (a n) *
    approxDPMinimaxRisk P target n (ε n) (δ n) W (T n)

/-- A finite-stage lower bound and one explicit approximate-DP attaining
sequence imply the exact projective normalized-risk limit.  Privacy of the
attaining mechanism and the finite-stage risk estimates are deliberately
separate hypotheses, supplied before this theorem is called. -/
theorem approxDPProjectiveNormalizedRisk_tendsto_of_finite_stage_bounds
    {X Θ : Type*} [MeasurableSpace X]
    {p : ℕ} (P : Θ → Measure X) (target : Θ → E p)
    (ε δ : ℕ → ℝ) (W : E p →L[ℝ] E p) (T : ℕ → Set Θ)
    (a : ℕ → ℝ) (stage : ℝ≥0 → ℕ → ℝ≥0∞)
    (upper : ℕ → ℝ≥0∞)
    (hstage : ∀ R j, stage R j ≤ liminf
      (fun n => approxDPProjectiveNormalizedRisk P target ε δ W T a n) atTop)
    (hRisk : ∀ n,
      approxDPProjectiveNormalizedRisk P target ε δ W T a n ≤ upper n)
    (hupper : Tendsto upper atTop (𝓝 (dpProjectiveCandidate stage))) :
    Tendsto
      (fun n => approxDPProjectiveNormalizedRisk P target ε δ W T a n)
      atTop (𝓝 (dpProjectiveCandidate stage)) := by
  exact dpProjective_risk_tendsto_of_finite_stage_bounds
    stage
    (fun n => approxDPProjectiveNormalizedRisk P target ε δ W T a n)
    upper hstage hRisk hupper

/-- The mechanism-level version of the preceding bridge.  A globally private
mechanism/readout sequence supplies the risk upper bound through the standard
approximate-DP postprocessing inequality; the normalized mechanism risk bound
and its limit remain explicit inputs. -/
theorem approxDPProjectiveNormalizedRisk_tendsto_of_finite_stage_mechanism_bounds
    {X Θ : Type*} [MeasurableSpace X]
    {p : ℕ} (P : Θ → Measure X) (target : Θ → E p)
    (ε δ : ℕ → ℝ) (W : E p →L[ℝ] E p) (T : ℕ → Set Θ)
    (a : ℕ → ℝ) (stage : ℝ≥0 → ℕ → ℝ≥0∞)
    (upper : ℕ → ℝ≥0∞)
    (hstage : ∀ R j, stage R j ≤ liminf
      (fun n => approxDPProjectiveNormalizedRisk P target ε δ W T a n) atTop)
    {Y : ℕ → Type*} [∀ n, MeasurableSpace (Y n)]
    (M : ∀ n, Mechanism X (Y n) n)
    (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (g : ∀ n, Y n → E p) (hg : ∀ n, Measurable (g n))
    (hMechanism : ∀ n,
      ENNReal.ofReal (a n) *
          mechanismWorstCaseRisk P target (M n) (g n) W (T n) ≤ upper n)
    (hupper : Tendsto upper atTop (𝓝 (dpProjectiveCandidate stage))) :
    Tendsto
      (fun n => approxDPProjectiveNormalizedRisk P target ε δ W T a n)
      atTop (𝓝 (dpProjectiveCandidate stage)) := by
  apply approxDPProjectiveNormalizedRisk_tendsto_of_finite_stage_bounds
    P target ε δ W T a stage upper hstage
  · intro n
    exact (mul_le_mul_right
        (approxDPMinimaxRisk_le_mechanism P target (M n) (hM n)
          (g n) (hg n) W (T n)) (ENNReal.ofReal (a n))).trans
      (hMechanism n)
  · exact hupper

/-! ## Conditional projective transcript as a concrete mechanism -/

namespace ConditionalTranscript

variable {X : Type*} [MeasurableSpace X] {n : ℕ}
  {Z : ℕ → Type*} [∀ j, MeasurableSpace (Z j)]

/-- The full adaptive transcript from a conditional-kernel construction,
viewed as a mechanism on the original dataset space. -/
def fullMechanism
    (T : ConditionalTranscript (D := Dataset X n) (Z := Z)) :
    Mechanism X (Π j, Z j) n where
  kernel := fullKernel T
  markov := fullKernel_markov T

/-- The mechanism obtained by releasing the first `k + 1` transcript
coordinates. -/
def prefixMechanism
    (T : ConditionalTranscript (D := Dataset X n) (Z := Z)) (k : ℕ) :
    Mechanism X (Π i : Finset.Iic k, Z i) n :=
  (fullMechanism T).postprocess
    (Preorder.frestrictLe (π := fun j ↦ Z j) k)
    (Preorder.measurable_frestrictLe k)

@[simp] theorem prefixMechanism_kernel_apply
    (T : ConditionalTranscript (D := Dataset X n) (Z := Z)) (k : ℕ)
    (S : Dataset X n) :
    (prefixMechanism T k).kernel S = (prefixKernel T k) S := by
  rw [prefixMechanism, Mechanism.postprocess_apply]
  change Measure.map (Preorder.frestrictLe k) (fullKernel T S) = prefixKernel T k S
  rw [← ProbabilityTheory.Kernel.map_apply (fullKernel T)
    (Preorder.measurable_frestrictLe k) S]
  rfl

/-- A loss depending on finitely many transcript coordinates has exactly the
same risk under the full transcript and the corresponding prefix mechanism.
This is the concrete risk bridge used before taking a projective limit. -/
theorem fullMechanism_prefixRisk
    (T : ConditionalTranscript (D := Dataset X n) (Z := Z)) (k : ℕ)
    (P : Measure (Dataset X n))
    (loss : (Π i : Finset.Iic k, Z i) → ℝ≥0∞)
    (hloss : Measurable loss) :
    mechanismRisk (fullMechanism T) P
        (fun z ↦ loss (Preorder.frestrictLe k z)) =
      mechanismRisk (prefixMechanism T k) P loss := by
  simpa [Function.comp_def, prefixMechanism] using
    (mechanismRisk_postprocess (fullMechanism T)
      (Preorder.frestrictLe (π := fun j ↦ Z j) k)
      (Preorder.measurable_frestrictLe k) P loss hloss).symm

/-- Prefix DP certificates close to the full adaptive transcript mechanism
on the full product sigma-algebra by measure-density of cylinders. -/
theorem fullMechanism_isApproxDP_of_prefix
    (T : ConditionalTranscript (D := Dataset X n) (Z := Z))
    {ε δ : ℝ}
    (hmarginal : ∀ k, IsApproxDP (prefixMechanism T k) ε δ) :
    IsApproxDP (fullMechanism T) ε δ := by
  change IsApproxDPKernel (fullKernel T) Adjacent ε δ
  have hmarginal' : ∀ k, IsApproxDPKernel (prefixKernel T k) Adjacent ε δ := by
    intro k S U hSU A hA
    simpa only [prefixMechanism_kernel_apply] using hmarginal k S U hSU A hA
  exact fullKernel_isApproxDP_of_prefix T hmarginal'

/-! ### Sequence-level finite-prefix risk transfer -/

/-- A finite-prefix risk upper bound transfers to the corresponding full
    transcript risks, even when both the sample size and the retained prefix
    vary.  The theorem only uses the exact finite-coordinate risk identity;
    the limit `C` and the prefix bounds remain explicit inputs. -/
theorem fullMechanism_risk_limsup_le_of_prefix
    {X : Type*} [MeasurableSpace X]
    {Z : ℕ → Type*} [∀ j, MeasurableSpace (Z j)]
    (T : ∀ n, ConditionalTranscript (D := Dataset X n) (Z := Z))
    (P : ∀ n, Measure (Dataset X n))
    (k : ℕ → ℕ)
    (loss : ∀ n, (Π i : Finset.Iic (k n), Z i) → ℝ≥0∞)
    (hloss : ∀ n, Measurable (loss n))
    (upper : ℕ → ℝ≥0∞) (C : ℝ≥0∞)
    (hRisk : ∀ n,
      mechanismRisk (prefixMechanism (T n) (k n)) (P n) (loss n) ≤ upper n)
    (hupper : Tendsto upper atTop (𝓝 C)) :
    limsup
      (fun n => mechanismRisk (fullMechanism (T n)) (P n)
        (fun z => loss n (Preorder.frestrictLe (k n) z))) atTop ≤ C := by
  apply dpProjective_limsup_le_of_attaining_sequence
    (fun n => mechanismRisk (fullMechanism (T n)) (P n)
      (fun z => loss n (Preorder.frestrictLe (k n) z))) upper C ?_ hupper
  intro n
  rw [fullMechanism_prefixRisk (T n) (k n) (P n) (loss n) (hloss n)]
  exact hRisk n

end ConditionalTranscript

/-! ## Generic projective transcript wrappers -/

namespace InfiniteTranscript

variable {X : Type*} [MeasurableSpace X] {n : ℕ}
  {Z : ℕ → Type*} [∀ j, MeasurableSpace (Z j)]

/-- Turn a supplied full transcript kernel into the mechanism interface used
by the DP risk functionals.  The full kernel is part of `T`; this wrapper
does not construct one from a projective family. -/
def fullMechanism
    (T : InfiniteTranscript (X := X) (n := n) Z) :
    Mechanism X (Π j, Z j) n where
  kernel := T.kernel
  markov := T.markov

/-- The mechanism retaining only the first `k` coordinates.  It is defined by
deterministic postprocessing of the supplied full mechanism, while the next
lemma identifies its kernel with the supplied finite marginal. -/
def prefixMechanism
    (T : InfiniteTranscript (X := X) (n := n) Z) (k : ℕ) :
    Mechanism X (Π i : Finset.range k, Z i) n :=
  (fullMechanism T).postprocess
    (Finset.range k).restrict (Finset.measurable_restrict (Finset.range k))

@[simp] theorem prefixMechanism_kernel_eq_marginal
    (T : InfiniteTranscript (X := X) (n := n) Z) (k : ℕ) :
    (prefixMechanism T k).kernel = T.marginal (Finset.range k) := by
  change T.kernel.map (Finset.range k).restrict =
    T.marginal (Finset.range k)
  exact T.marginal_map (Finset.range k)

/-- The mechanism retaining an arbitrary finite set of transcript coordinates.
Unlike `prefixMechanism`, this interface does not force the retained set to be
a canonical initial segment; its output law is still the supplied projective
marginal, by the explicit map field of `InfiniteTranscript`. -/
def finiteMechanism
    (T : InfiniteTranscript (X := X) (n := n) Z) (s : Finset ℕ) :
    Mechanism X (Π i : s, Z i) n :=
  (fullMechanism T).postprocess s.restrict
    (Finset.measurable_restrict s)

@[simp] theorem finiteMechanism_kernel_eq_marginal
    (T : InfiniteTranscript (X := X) (n := n) Z) (s : Finset ℕ) :
    (finiteMechanism T s).kernel = T.marginal s := by
  change T.kernel.map s.restrict = T.marginal s
  exact T.marginal_map s

/-- A loss on any finite coordinate set has the same risk under the full
transcript and the corresponding finite marginal. -/
theorem fullMechanism_finiteRisk
    (T : InfiniteTranscript (X := X) (n := n) Z) (s : Finset ℕ)
    (P : Measure (Dataset X n))
    (loss : (Π i : s, Z i) → ℝ≥0∞)
    (hloss : Measurable loss) :
    mechanismRisk (fullMechanism T) P
        (fun z ↦ loss (s.restrict z)) =
      mechanismRisk (finiteMechanism T s) P loss := by
  simpa [Function.comp_def, finiteMechanism] using
    (mechanismRisk_postprocess (fullMechanism T) s.restrict
      (Finset.measurable_restrict s) P loss hloss).symm

/-- Each finite marginal inherits a common relation-parametrized DP
certificate.  The only operation is the measurable finite-coordinate
postprocessing map. -/
theorem prefixMechanism_isApproxDP_of_marginals
    (T : InfiniteTranscript (X := X) (n := n) Z)
    {R : Dataset X n → Dataset X n → Prop} {ε δ : ℝ}
    (hmarginal : ∀ s, IsApproxDPKernel (T.marginal s) R ε δ)
    (k : ℕ) :
    IsApproxDPKernel (prefixMechanism T k).kernel R ε δ := by
  rw [prefixMechanism_kernel_eq_marginal]
  exact hmarginal (Finset.range k)

/-- Finite marginal DP closes to the supplied full mechanism on the product
sigma-algebra; the input relation remains arbitrary. -/
theorem fullMechanism_isApproxDP_of_marginals
    (T : InfiniteTranscript (X := X) (n := n) Z)
    {R : Dataset X n → Dataset X n → Prop} {ε δ : ℝ}
    (hmarginal : ∀ s, IsApproxDPKernel (T.marginal s) R ε δ) :
    IsApproxDPKernel (fullMechanism T).kernel R ε δ := by
  change IsApproxDPKernel T.kernel R ε δ
  exact InfiniteTranscript.isApproxDP_of_cylinder T hmarginal

/- The finite adaptive-composition certificate has a direct mechanism-level
   entry point.  The prefix mechanisms expose exactly the canonical marginal
   kernels consumed by the numerical infinite-budget bridge; summability
   and nonnegative budgets remain explicit. -/
theorem fullMechanism_isApproxDP_of_finite_prefix_budgets
    (T : InfiniteTranscript (X := X) (n := n) Z)
    (ε δ : ℕ → ℝ)
    (hmarginal : ∀ k, IsApproxDP (prefixMechanism T k)
      (approxDPBudgetFin k (fun j : Fin k => ε j)
        (fun j : Fin k => δ j)).1
      (approxDPBudgetFin k (fun j : Fin k => ε j)
        (fun j : Fin k => δ j)).2)
    (hε : Summable ε) (hδ : Summable δ)
    (hε_nonneg : ∀ i, 0 ≤ ε i) (hδ_nonneg : ∀ i, 0 ≤ δ i) :
    IsApproxDP (fullMechanism T)
      (approxDPBudgetInfinite ε δ).1 (approxDPBudgetInfinite ε δ).2 := by
  change IsApproxDPKernel T.kernel Adjacent
    (approxDPBudgetInfinite ε δ).1 (approxDPBudgetInfinite ε δ).2
  apply InfiniteTranscript.isApproxDP_of_finite_prefix_budgets
    T ε δ
  · intro k S U hSU A hA
    simpa only [prefixMechanism_kernel_eq_marginal] using
      hmarginal k S U hSU A hA
  · exact hε
  · exact hδ
  · exact hε_nonneg
  · exact hδ_nonneg

/-- A finite-prefix loss has exactly the same risk when evaluated from the
full mechanism or from its corresponding finite marginal. -/
theorem fullMechanism_prefixRisk
    (T : InfiniteTranscript (X := X) (n := n) Z) (k : ℕ)
    (P : Measure (Dataset X n))
    (loss : (Π i : Finset.range k, Z i) → ℝ≥0∞)
    (hloss : Measurable loss) :
    mechanismRisk (fullMechanism T) P
        (fun z ↦ loss ((Finset.range k).restrict z)) =
      mechanismRisk (prefixMechanism T k) P loss := by
  simpa [Function.comp_def, prefixMechanism] using
    (mechanismRisk_postprocess (fullMechanism T)
      (Finset.range k).restrict
      (Finset.measurable_restrict (Finset.range k)) P loss hloss).symm

/-- A prefix risk upper bound transfers to the full supplied projective
transcript, allowing both the sample size and retained prefix to vary. -/
theorem fullMechanism_risk_limsup_le_of_prefix
    {X : Type*} [MeasurableSpace X]
    {Z : ℕ → Type*} [∀ j, MeasurableSpace (Z j)]
    (T : ∀ n, InfiniteTranscript (X := X) (n := n) Z)
    (P : ∀ n, Measure (Dataset X n))
    (k : ℕ → ℕ)
    (loss : ∀ n, (Π i : Finset.range (k n), Z i) → ℝ≥0∞)
    (hloss : ∀ n, Measurable (loss n))
    (upper : ℕ → ℝ≥0∞) (C : ℝ≥0∞)
    (hRisk : ∀ n,
      mechanismRisk (prefixMechanism (T n) (k n)) (P n) (loss n) ≤ upper n)
    (hupper : Tendsto upper atTop (𝓝 C)) :
    limsup
      (fun n => mechanismRisk (fullMechanism (T n)) (P n)
        (fun z => loss n ((Finset.range (k n)).restrict z))) atTop ≤ C := by
  apply dpProjective_limsup_le_of_attaining_sequence
    (fun n => mechanismRisk (fullMechanism (T n)) (P n)
      (fun z => loss n ((Finset.range (k n)).restrict z))) upper C ?_ hupper
  intro n
  rw [fullMechanism_prefixRisk (T n) (k n) (P n) (loss n) (hloss n)]
  exact hRisk n

/-- Direct risk interface for a sequence of externally supplied projective
limit kernels.  The finite marginal maps and Markov certificates are explicit
inputs; the theorem only packages them into `InfiniteTranscript` values before
using the prefix-risk identity. -/
theorem fullMechanism_risk_limsup_le_of_supplied_projective_limit
    {X : Type*} [MeasurableSpace X]
    {Z : ℕ → Type*} [∀ j, MeasurableSpace (Z j)]
    (K : ∀ n, Kernel (Dataset X n) (Π j, Z j))
    (hK : ∀ n, IsMarkovKernel (K n))
    (marginal : ∀ n, (s : Finset ℕ) →
      Kernel (Dataset X n) (Π i : s, Z i))
    (hmarginal : ∀ n s, (K n).map s.restrict = marginal n s)
    (P : ∀ n, Measure (Dataset X n))
    (k : ℕ → ℕ)
    (loss : ∀ n, (Π i : Finset.range (k n), Z i) → ℝ≥0∞)
    (hloss : ∀ n, Measurable (loss n))
    (upper : ℕ → ℝ≥0∞) (C : ℝ≥0∞)
    (hRisk : ∀ n,
      mechanismRisk
        (prefixMechanism
          (ofSuppliedProjectiveLimit (K n) (hK n) (marginal n)
            (hmarginal n)) (k n))
        (P n) (loss n) ≤ upper n)
    (hupper : Tendsto upper atTop (𝓝 C)) :
    limsup
      (fun n => mechanismRisk
        (fullMechanism
          (ofSuppliedProjectiveLimit (K n) (hK n) (marginal n)
            (hmarginal n)))
        (P n)
        (fun z => loss n ((Finset.range (k n)).restrict z))) atTop ≤ C := by
  let T : ∀ n, InfiniteTranscript (X := X) (n := n) Z := fun n =>
    ofSuppliedProjectiveLimit (K n) (hK n) (marginal n) (hmarginal n)
  have h := fullMechanism_risk_limsup_le_of_prefix
    T P k loss hloss upper C (fun n => by
      simpa [T] using hRisk n) hupper
  simpa [T] using h

/-- Direct risk interface for arbitrary finite-coordinate approximations of a
sequence of externally supplied projective limit kernels.  The retained
coordinate set may vary with the sample size, so this covers finite-cylinder
approximations that are not canonical prefixes while keeping the full kernel,
finite marginals, and their map identities explicit. -/
theorem fullMechanism_risk_limsup_le_of_supplied_finite_coordinates
    {X : Type*} [MeasurableSpace X]
    {Z : ℕ → Type*} [∀ j, MeasurableSpace (Z j)]
    (K : ∀ n, Kernel (Dataset X n) (Π j, Z j))
    (hK : ∀ n, IsMarkovKernel (K n))
    (marginal : ∀ n, (s : Finset ℕ) →
      Kernel (Dataset X n) (Π i : s, Z i))
    (hmarginal : ∀ n s, (K n).map s.restrict = marginal n s)
    (P : ∀ n, Measure (Dataset X n))
    (s : ∀ n, Finset ℕ)
    (loss : ∀ n, (Π i : s n, Z i) → ℝ≥0∞)
    (hloss : ∀ n, Measurable (loss n))
    (upper : ℕ → ℝ≥0∞) (C : ℝ≥0∞)
    (hRisk : ∀ n,
      mechanismRisk
        (finiteMechanism
          (ofSuppliedProjectiveLimit (K n) (hK n) (marginal n)
            (hmarginal n)) (s n))
        (P n) (loss n) ≤ upper n)
    (hupper : Tendsto upper atTop (𝓝 C)) :
    limsup
      (fun n => mechanismRisk
        (fullMechanism
          (ofSuppliedProjectiveLimit (K n) (hK n) (marginal n)
            (hmarginal n)))
        (P n)
        (fun z => loss n ((s n).restrict z))) atTop ≤ C := by
  apply dpProjective_limsup_le_of_attaining_sequence
    (fun n => mechanismRisk
      (fullMechanism
        (ofSuppliedProjectiveLimit (K n) (hK n) (marginal n)
          (hmarginal n)))
      (P n)
      (fun z => loss n ((s n).restrict z))) upper C ?_ hupper
  intro n
  rw [fullMechanism_finiteRisk
    (ofSuppliedProjectiveLimit (K n) (hK n) (marginal n)
      (hmarginal n)) (s n) (P n) (loss n) (hloss n)]
  exact hRisk n

section ProjectiveFamily

variable [∀ j, StandardBorelSpace (Z j)]
  (P : (s : Finset ℕ) → Kernel (Dataset X n) (Π i : s, Z i))
  [∀ s, IsMarkovKernel (P s)]
  (hP : ∀ S, IsProjectiveMeasureFamily (fun s => P s S))

/-- The full mechanism has exactly the risk of the supplied marginal for any
finite-coordinate measurable loss, including infinite loss and the empty set. -/
theorem ofProjectiveFamily_finiteRisk
    (s : Finset ℕ) (Q : Measure (Dataset X n))
    (loss : (Π i : s, Z i) → ℝ≥0∞) (hloss : Measurable loss) :
    mechanismRisk (fullMechanism (ofProjectiveFamily P hP)) Q
      (fun z => loss (s.restrict z)) =
    mechanismRisk ({kernel := P s, markov := inferInstance} : Mechanism X (Π i : s, Z i) n)
      Q loss := by
  rw [fullMechanism_finiteRisk _ _ _ _ hloss]
  congr 1
  apply Mechanism.ext
  exact finiteMechanism_kernel_eq_marginal (ofProjectiveFamily P hP) s

end ProjectiveFamily

end InfiniteTranscript

end FormalDP
