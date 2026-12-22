import FormalDP.Papers.PreciseEfficiency.Geometry.Unified.Region

/-!
# Papers / PreciseEfficiency / Geometry / Unified / Projective

Fixed finite observations are ordered by measurable refinement.  This file records
that order at the statistic and variational levels, without constructing a
projective-limit experiment.
-/

section

noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace FormalDP

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
variable {p : ℕ}

/-- Pulling a statistic back through two observations is associative.  The
statement keeps the measurable witnesses explicit so it can be used at the
finite-partition interface without proof-term bookkeeping. -/
theorem UnitDiameterStatistic.comap_comap
    {C D H : Type*} [MeasurableSpace C] [MeasurableSpace D]
    [MeasurableSpace H] [NormedAddCommGroup H] [BorelSpace H]
    [SecondCountableTopology H]
    (Φ : UnitDiameterStatistic D H) (g : C → D) (hg : Measurable g)
    (f : X → C) (hf : Measurable f) :
    (Φ.comap g hg).comap f hf = Φ.comap (g ∘ f) (hg.comp hf) := by
  rfl

/-- Variational value of a fixed finite observation.  The infimum ranges over
all finite-dimensional diameter-one readouts of that observation. -/
def partitionEfficiencyCandidate
    (s : Score μ p) {C : Type*} [MeasurableSpace C] [Fintype C]
    (f : X → C) (hf : Measurable f) (W : Matrix (Fin p) (Fin p) ℝ)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) : ℝ≥0∞ :=
  ⨅ d : ℕ, ⨅ Φ : UnitDiameterStatistic C (E d),
    extendedInverseLoss W (unifiedStatisticInformation s (Φ.comap f hf) hβ)

/-- At the privacy endpoint, the fixed-partition variational value is obtained
by applying the factor-two information identity to every finite readout.  The
statement keeps the readout infimum explicit, so it does not identify a
projective limit with the ambient private constant. -/
theorem partitionEfficiencyCandidate_zero
    (s : Score μ p) {C : Type*} [MeasurableSpace C] [Fintype C]
    (f : X → C) (hf : Measurable f) (W : Matrix (Fin p) (Fin p) ℝ) :
    partitionEfficiencyCandidate s f hf W
        (by constructor <;> norm_num : (0 : ℝ) ∈ Set.Icc 0 1) =
      ⨅ d : ℕ, ⨅ Φ : UnitDiameterStatistic C (E d),
        ENNReal.ofReal (1 / 2 : ℝ) *
          extendedInverseLoss W
            (operatorMatrix p
              (gram (scoreOperator s (Φ.comap f hf).toFun
                ((Φ.comap f hf).memLp μ 2)))) := by
  unfold partitionEfficiencyCandidate
  apply iInf_congr
  intro d
  apply iInf_congr
  intro Φ
  rw [unifiedStatisticInformation_zero]
  have hJ :
      (operatorMatrix p
        (gram (scoreOperator s (Φ.comap f hf).toFun
          ((Φ.comap f hf).memLp μ 2)))).PosSemidef := by
    exact (operatorMatrix_posSemidef_iff _).mpr (gram_positiveSemidefinite _)
  rw [extendedInverseLoss_smul_information W hJ (by norm_num : (0 : ℝ) < 2)]
  norm_num

/-! ### Constant-channel endpoint -/

/-- A constant finite observation carries no score information after any
finite-dimensional diameter-one readout.  The statement is pointwise in the
readout and therefore does not identify a projective limit with the ambient
experiment. -/
theorem partitionEfficiencyCandidate_const_observation_information_zero
    (s : Score μ p) {C : Type*} [MeasurableSpace C] [Fintype C]
    (c : C) (d : ℕ) (Φ : UnitDiameterStatistic C (E d))
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    unifiedStatisticInformation s
        (Φ.comap (fun _ : X => c) measurable_const) hβ = 0 := by
  unfold unifiedStatisticInformation
  have hscore : scoreOperator s
      (Φ.comap (fun _ : X => c) measurable_const).toFun
      ((Φ.comap (fun _ : X => c) measurable_const).memLp μ 2) = 0 := by
    simpa [UnitDiameterStatistic.comap, Function.comp_def] using
      (scoreOperator_const s (Φ.toFun c))
  have hmatrix : statisticScoreMatrix s
      (Φ.comap (fun _ : X => c) measurable_const) = 0 := by
    unfold statisticScoreMatrix
    rw [hscore]
    simp
  rw [hmatrix]
  exact unifiedMatrixInformation_zero_map
    (statisticCovarianceMatrix_posSemidef
      (Φ.comap (fun _ : X => c) measurable_const)) hβ

/-- At a constant observation, the fixed-partition variational candidate
reduces exactly to the infimum of the loss evaluated at zero information.
This is the strict constant-channel endpoint used at zero sampling share. -/
theorem partitionEfficiencyCandidate_const_observation
    (s : Score μ p) {C : Type*} [MeasurableSpace C] [Fintype C]
    (c : C) (W : Matrix (Fin p) (Fin p) ℝ)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    partitionEfficiencyCandidate s (fun _ : X => c) measurable_const W hβ =
      extendedInverseLoss W 0 := by
  unfold partitionEfficiencyCandidate
  letI (d : ℕ) : Nonempty (UnitDiameterStatistic C (E d)) :=
    ⟨UnitDiameterStatistic.const 0⟩
  simp_rw [partitionEfficiencyCandidate_const_observation_information_zero s c]
  simp

/-- A nonzero PSD weight assigns infinite extended inverse loss to zero
information.  This makes the no-information endpoint explicit while keeping
the degenerate zero-weight case separate. -/
theorem extendedInverseLoss_zero_information_eq_top
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosSemidef) (hW0 : W ≠ 0) :
    extendedInverseLoss W 0 = ∞ := by
  apply (extendedInverseLoss_eq_top_iff_kernel hW Matrix.PosSemidef.zero).mpr
  obtain ⟨i, j, hij⟩ : ∃ i j, W i j ≠ 0 := by
    by_contra h
    push Not at h
    apply hW0
    ext i j
    exact h i j
  refine ⟨Pi.single j 1, ?_, ?_⟩
  · ext k
    simp
  intro hz
  have hi := congrFun hz i
  rw [Matrix.mulVec_single_one] at hi
  exact hij (by simpa using hi)

/-- A measurable refinement cannot increase the fixed-partition variational
value: every readout of the coarse observation is available after refinement. -/
theorem partitionEfficiencyCandidate_mono
    {C D : Type*} [MeasurableSpace C] [MeasurableSpace D]
    [Fintype C] [Fintype D]
    (s : Score μ p) (f : X → C) (hf : Measurable f)
    (g : C → D) (hg : Measurable g) (W : Matrix (Fin p) (Fin p) ℝ)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    partitionEfficiencyCandidate s f hf W hβ ≤
      partitionEfficiencyCandidate s (g ∘ f) (hg.comp hf) W hβ := by
  unfold partitionEfficiencyCandidate
  refine le_iInf (fun d => ?_)
  refine le_iInf (fun Φ => ?_)
  refine iInf_le_of_le d (iInf_le_of_le (Φ.comap g hg) ?_)
  rw [UnitDiameterStatistic.comap_comap]

/-- Refinement monotonicity composes along a finite chain of observations.  This
is the finite-stage directed-order interface; it does not take a supremum or a
projective limit. -/
theorem partitionEfficiencyCandidate_mono_comp
    {C D H : Type*} [MeasurableSpace C] [MeasurableSpace D]
    [MeasurableSpace H]
    [Fintype C] [Fintype D] [Fintype H]
    (s : Score μ p) (f : X → C) (hf : Measurable f)
    (g : C → D) (hg : Measurable g)
    (r : D → H) (hr : Measurable r) (W : Matrix (Fin p) (Fin p) ℝ)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    partitionEfficiencyCandidate s f hf W hβ ≤
      partitionEfficiencyCandidate s (r ∘ g ∘ f)
        ((hr.comp hg).comp hf) W hβ := by
  exact (partitionEfficiencyCandidate_mono s f hf g hg W hβ).trans
    (partitionEfficiencyCandidate_mono s (g ∘ f) (hg.comp hf) r hr W hβ)

/-! ### Fixed finite refining sequences -/

/-- The variational value along a sequence of finite observations with a
common finite codomain.  A genuine refinement has the preceding observation
as a measurable postprocessing of the next one, so its finite-stage values
form a decreasing sequence.  This is only an order-theoretic infimum; it
deliberately carries no limiting observation or limiting kernel. -/
def partitionEfficiencyCandidateInf
    (s : Score μ p) {C : ℕ → Type*}
    [∀ n, MeasurableSpace (C n)] [∀ n, Fintype (C n)]
    (f : ∀ n, X → C n) (hf : ∀ n, Measurable (f n))
    (W : Matrix (Fin p) (Fin p) ℝ)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) : ℝ≥0∞ :=
  ⨅ n, partitionEfficiencyCandidate s (f n) (hf n) W hβ

/-- A measurable refining sequence has nonincreasing finite-stage variational
values.  The refinement relation is pointwise, so the result is usable even
when the chosen measurable witnesses are not definitionally equal. -/
theorem partitionEfficiencyCandidate_antitone_of_refining
    (s : Score μ p) {C : ℕ → Type*}
    [∀ n, MeasurableSpace (C n)] [∀ n, Fintype (C n)]
    (f : ∀ n, X → C n) (hf : ∀ n, Measurable (f n))
    (g : ∀ n, C (n + 1) → C n) (hg : ∀ n, Measurable (g n))
    (href : ∀ n x, f n x = g n (f (n + 1) x))
    (W : Matrix (Fin p) (Fin p) ℝ)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    Antitone (fun n => partitionEfficiencyCandidate s (f n) (hf n) W hβ) := by
  apply antitone_nat_of_succ_le
  intro n
  have hfg : f n = g n ∘ f (n + 1) := by
    funext x
    exact href n x
  calc
    partitionEfficiencyCandidate s (f (n + 1)) (hf (n + 1)) W hβ ≤
        partitionEfficiencyCandidate s (g n ∘ f (n + 1))
          ((hg n).comp (hf (n + 1))) W hβ :=
      partitionEfficiencyCandidate_mono s (f (n + 1)) (hf (n + 1))
        (g n) (hg n) W hβ
    _ = partitionEfficiencyCandidate s (f n) (hf n) W hβ := by
      simpa only [hfg]

/-- The finite-stage values of a refining sequence converge to their order
infimum.  This is the precise projective candidate limit available at the
finite variational level; no projective-limit kernel is constructed. -/
theorem partitionEfficiencyCandidate_tendsto_inf_of_refining
    (s : Score μ p) {C : ℕ → Type*}
    [∀ n, MeasurableSpace (C n)] [∀ n, Fintype (C n)]
    (f : ∀ n, X → C n) (hf : ∀ n, Measurable (f n))
    (g : ∀ n, C (n + 1) → C n) (hg : ∀ n, Measurable (g n))
    (href : ∀ n x, f n x = g n (f (n + 1) x))
    (W : Matrix (Fin p) (Fin p) ℝ)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto
      (fun n => partitionEfficiencyCandidate s (f n) (hf n) W hβ)
      atTop (𝓝 (partitionEfficiencyCandidateInf s f hf W hβ)) := by
  exact tendsto_atTop_iInf
    (partitionEfficiencyCandidate_antitone_of_refining
      s f hf g hg href W hβ)

/-- The infimum projective candidate lies below every finite stage. -/
theorem partitionEfficiencyCandidateInf_le
    (s : Score μ p) {C : ℕ → Type*}
    [∀ n, MeasurableSpace (C n)] [∀ n, Fintype (C n)]
    (f : ∀ n, X → C n) (hf : ∀ n, Measurable (f n))
    (W : Matrix (Fin p) (Fin p) ℝ)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    partitionEfficiencyCandidateInf s f hf W hβ ≤
      partitionEfficiencyCandidate s (f n) (hf n) W hβ := by
  exact iInf_le (fun m => partitionEfficiencyCandidate s (f m) (hf m) W hβ) n


end FormalDP
end

end
