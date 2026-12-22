import FormalDP.Papers.PreciseEfficiency.LowerBounds.ApproximateDP

/-!
# Papers / PreciseEfficiency / LowerBounds / DP / SequencePair

Sequence-level assembly for the finite record-contraction pair bound.  The
two local alternatives and their parameter windows may vary with the sample
size; the theorem only packages the order and limit passage.  It does not
identify a tangent-space profile or construct a local alternative sequence.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal RealInnerProductSpace Topology

namespace FormalDP

variable {p : ℕ}

/-- A finite record-contraction pair lower bound can be multiplied by the
manuscript's DP scale and passed to a local minimax `liminf`.  Membership of
the two alternatives in the moving window is required only eventually; the
limit of the explicit pair expression is left as a hypothesis so that model
specific TV and profile calculations remain separate. -/
theorem approxDPMinimaxRisk_liminf_ge_recordContraction_pair_sequence
    {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    (P : Θ → Measure X) [∀ θ, IsProbabilityMeasure (P θ)]
    (target : Θ → E p) (W : E p →L[ℝ] E p)
    (hW : PositiveSemidefinite W)
    (ε δ : ℕ → ℝ) (a b : ℕ → Θ) (T : ℕ → Set Θ)
    (ha : ∀ᶠ n in atTop, a n ∈ T n)
    (hb : ∀ᶠ n in atTop, b n ∈ T n)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    {C : ℝ≥0∞}
    (hpair : Tendsto
      (fun n =>
        ENNReal.ofReal (dpSigmaSq n (ε n) (δ n)) *
          (ENNReal.ofReal
            (⟪target (a n) - target (b n),
              W (target (a n) - target (b n))⟫ / 8) *
            (1 - ENNReal.ofReal
              ((recordContractionFactor (ε n)
                  (probabilityTV (P (a n)) (P (b n))).toReal ^ n).toReal - 1 +
                (recordContractionDefect (ε n) (δ n)
                  (probabilityTV (P (a n)) (P (b n))).toReal n).toReal))))
      atTop (𝓝 C)) :
    C ≤ liminf
      (fun n => ENNReal.ofReal (dpSigmaSq n (ε n) (δ n)) *
        approxDPMinimaxRisk P target n (ε n) (δ n) W (T n)) atTop := by
  have hevent : ∀ᶠ n in atTop,
      ENNReal.ofReal (dpSigmaSq n (ε n) (δ n)) *
          (ENNReal.ofReal
            (⟪target (a n) - target (b n),
              W (target (a n) - target (b n))⟫ / 8) *
            (1 - ENNReal.ofReal
              ((recordContractionFactor (ε n)
                  (probabilityTV (P (a n)) (P (b n))).toReal ^ n).toReal - 1 +
                (recordContractionDefect (ε n) (δ n)
                  (probabilityTV (P (a n)) (P (b n))).toReal n).toReal))) ≤
        ENNReal.ofReal (dpSigmaSq n (ε n) (δ n)) *
          approxDPMinimaxRisk P target n (ε n) (δ n) W (T n) := by
    filter_upwards [ha, hb] with n ha_n hb_n
    have h := approxDPMinimaxRisk_ge_pair_of_recordContraction
      P target W hW n (ε n) (δ n) (a n) (b n) (T n)
      ha_n hb_n (hε n) (hδ n)
    exact mul_le_mul_right h (ENNReal.ofReal (dpSigmaSq n (ε n) (δ n)))
  calc
    C = liminf
        (fun n =>
          ENNReal.ofReal (dpSigmaSq n (ε n) (δ n)) *
            (ENNReal.ofReal
              (⟪target (a n) - target (b n),
                W (target (a n) - target (b n))⟫ / 8) *
              (1 - ENNReal.ofReal
                ((recordContractionFactor (ε n)
                    (probabilityTV (P (a n)) (P (b n))).toReal ^ n).toReal - 1 +
                  (recordContractionDefect (ε n) (δ n)
                    (probabilityTV (P (a n)) (P (b n))).toReal n).toReal)))) atTop :=
      hpair.liminf_eq.symm
    _ ≤ liminf
        (fun n => ENNReal.ofReal (dpSigmaSq n (ε n) (δ n)) *
          approxDPMinimaxRisk P target n (ε n) (δ n) W (T n)) atTop :=
      liminf_le_liminf hevent (by isBoundedDefault) (by isBoundedDefault)

/-! ### Finite families of pair sequences -/

/-- A finite family of record-contraction pair limits has a common minimax
lower bound given by their finite supremum.  The data law, target, loss, and
moving window are common across the family; only the two local alternatives
and their limiting pair constants may vary with the finite index.  This is a
finite-dimensional risk bridge and makes no assertion about a full tangent
space, profile-kernel extension, or projective limit. -/
theorem approxDPMinimaxRisk_liminf_ge_finset_recordContraction_pair_sequences
    {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    {p : ℕ} {ι : Type*}
    (I : Finset ι) (hI : I.Nonempty)
    (P : Θ → Measure X) [∀ θ, IsProbabilityMeasure (P θ)]
    (target : Θ → E p) (W : E p →L[ℝ] E p)
    (hW : PositiveSemidefinite W)
    (ε δ : ℕ → ℝ) (a b : ι → ℕ → Θ) (T : ℕ → Set Θ)
    (C : ι → ℝ≥0∞)
    (ha : ∀ i ∈ I, ∀ᶠ n in atTop, a i n ∈ T n)
    (hb : ∀ i ∈ I, ∀ᶠ n in atTop, b i n ∈ T n)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hpair : ∀ i ∈ I, Tendsto
      (fun n =>
        ENNReal.ofReal (dpSigmaSq n (ε n) (δ n)) *
          (ENNReal.ofReal
            (⟪target (a i n) - target (b i n),
              W (target (a i n) - target (b i n))⟫ / 8) *
            (1 - ENNReal.ofReal
              ((recordContractionFactor (ε n)
                  (probabilityTV (P (a i n)) (P (b i n))).toReal ^ n).toReal - 1 +
                (recordContractionDefect (ε n) (δ n)
                  (probabilityTV (P (a i n)) (P (b i n))).toReal n).toReal))))
      atTop (𝓝 (C i))) :
    I.sup' hI C ≤
      liminf (fun n => ENNReal.ofReal (dpSigmaSq n (ε n) (δ n)) *
        approxDPMinimaxRisk P target n (ε n) (δ n) W (T n)) atTop := by
  apply Finset.sup'_le hI
  intro i hi
  exact approxDPMinimaxRisk_liminf_ge_recordContraction_pair_sequence
    P target W hW ε δ (a i) (b i) T (ha i hi) (hb i hi) hε hδ
    (hpair i hi)

end FormalDP
