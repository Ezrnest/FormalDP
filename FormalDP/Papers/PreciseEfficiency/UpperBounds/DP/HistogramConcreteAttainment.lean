import FormalDP.PrivateStatistics.HistogramZeroMass
import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.VectorTruncatedLaplaceSamplingEndpoint
import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.HistogramAttainment
import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.HistogramPartitionConstruction

/-!
# Papers / PreciseEfficiency / UpperBounds / DP / HistogramConcreteAttainment

This file connects the null-cell representative with the concrete normalized
finite-alphabet truncated-Laplace histogram.  The categorical law represented
by the partition is supplied explicitly, as are the coordinate budget,
positive-mass, and sampling/noise limit hypotheses.  The zero-sample branch is
made deterministic; this only fixes the total sequence at a finite prefix and
keeps every risk statement well-typed.

The bridge is a source-space minimax upper bound for a singleton parameter.  It
does not prove a uniform partition residual estimate or identify a matching lower
bound.  The final section removes the partition and categorical-law hypotheses
for the manuscript's `L¹`-C¹ density-score model by selecting them from the model
itself; the two normalized limits still have to be supplied by the caller.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace FormalDP

/-! ## Concrete release after null-cell merging -/

/--
For a measurable finite partition whose pushforward law is the categorical law
`q`, merging all null cells into one positive cell preserves the concrete
count-channel/profile experiment and yields the same normalized truncated-
Laplace risk.  The resulting recordwise preprocessed mechanism is private, and
the explicit finite-product risk terms give a source-space singleton minimax
limsup upper bound.

The partition, its categorical-law identification, the half-defect condition,
and the two normalized limits are all hypotheses.  Thus the theorem is a
concrete attainment bridge, rather than an automatic proof of the manuscript's
partition or uniformity lemmas.
-/
theorem exists_mergeNullCells_categoricalCountVectorMeanTruncatedLaplace_minimax_limsup_le
    {X : Type*} {d : ℕ} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P]
    (f : X → Option (Fin d)) (hf : Measurable f)
    (q : CategoricalParameter d)
    (hLaw : P.map f = categoricalLaw q)
    (ε δ : ℕ → Fin d → ℝ) (a : ℕ → ℝ) (C : ℝ)
    (hε : ∀ n j, 0 < ε n j) (hδ : ∀ n j, 0 < δ n j)
    (hδhalf : ∀ n j, δ n j ≤ 1 / 2)
    (_hpos : ∀ᶠ n in atTop, 0 < n)
    (ha : ∀ n, 0 ≤ a n)
    (hquery : Tendsto
      (fun n => a n * (n : ℝ)⁻¹ ^ 2 *
        ((n : ℝ) * Matrix.trace (categoricalCovariance q.val)))
      atTop (𝓝 0))
    (hnoise : Tendsto
      (fun n => a n * (n : ℝ)⁻¹ ^ 2 *
        ∑ j : Fin d, ∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw
          (ε n j) (dpTruncatedLaplaceRadius (ε n j) (δ n j)))
      atTop (𝓝 C)) :
    ∃ c₀ : Option (Fin d), P (f ⁻¹' {c₀}) ≠ 0 ∧
      (∀ c ∈ Set.range (mergeNullCells (P := P) f c₀),
        P (mergeNullCells (P := P) f c₀ ⁻¹' {c}) ≠ 0) ∧
      (∀ n : ℕ,
        (categoricalCountVectorTruncatedLaplaceRelease (d := d) (n := n)
          (ε n) (δ n) (hε n) (hδ n)).countChannel ∘ₘ
            iidCountLaw (P.map (mergeNullCells (P := P) f c₀)) n =
        (categoricalCountVectorTruncatedLaplaceRelease (d := d) (n := n)
          (ε n) (δ n) (hε n) (hδ n)).countChannel ∘ₘ
            iidCountLaw (P.map f) n) ∧
      (∀ n : ℕ,
        (categoricalCountVectorTruncatedLaplaceRelease (d := d) (n := n)
          (ε n) (δ n) (hε n) (hδ n)).countChannel =
          categoricalCountProfileVectorTruncatedLaplaceKernel (d := d) (n := n)
            (ε n) (δ n) (hε n) (hδ n)) ∧
      limsup (fun n : ℕ => ENNReal.ofReal (a n) *
        approxDPMinimaxRisk
          (fun _ : Unit => P) (fun _ : Unit => q.val) n
          (approxDPBudgetFin d (ε n) (δ n)).1
          (approxDPBudgetFin d (ε n) (δ n)).2
          (ContinuousLinearMap.id ℝ (E d))
          ({()} : Set Unit)) atTop ≤
        ENNReal.ofReal C := by
  classical
  obtain ⟨c₀, hc₀⟩ := finitePartition_exists_positive_fiber (P := P) f hf
  let f₀ : X → Option (Fin d) := mergeNullCells (P := P) f c₀
  have hf₀ : Measurable f₀ := by
    exact mergeNullCells_measurable (P := P) f c₀ hf
  have hposCells : ∀ c ∈ Set.range f₀, P (f₀ ⁻¹' {c}) ≠ 0 := by
    exact mergeNullCells_positive_range (P := P) f c₀ hc₀
  have hLaw₀ : P.map f₀ = categoricalLaw q := by
    calc
      P.map f₀ = P.map f := by
        exact mergeNullCells_map_eq (P := P) f c₀
      _ = categoricalLaw q := hLaw
  have hchannel : ∀ n : ℕ,
      (categoricalCountVectorTruncatedLaplaceRelease (d := d) (n := n)
        (ε n) (δ n) (hε n) (hδ n)).countChannel ∘ₘ iidCountLaw
          (P.map f₀) n =
        (categoricalCountVectorTruncatedLaplaceRelease (d := d) (n := n)
          (ε n) (δ n) (hε n) (hδ n)).countChannel ∘ₘ iidCountLaw
          (P.map f) n := by
    intro n
    exact Mechanism.countChannel_iidLaw_mergeNullCells
      (P := P)
      (categoricalCountVectorTruncatedLaplaceRelease (d := d) (n := n)
        (ε n) (δ n) (hε n) (hδ n)) f c₀
  have hprofile : ∀ n : ℕ,
      (categoricalCountVectorTruncatedLaplaceRelease (d := d) (n := n)
        (ε n) (δ n) (hε n) (hδ n)).countChannel =
        categoricalCountProfileVectorTruncatedLaplaceKernel (d := d) (n := n)
          (ε n) (δ n) (hε n) (hδ n) := by
    intro n
    ext c A hA
    exact congrArg (fun K : Measure (E d) => K A)
      (categoricalCountVectorTruncatedLaplaceRelease_countChannel_eq_profileKernel
        (d := d) (n := n) (ε n) (δ n) (hε n) (hδ n) c)
  let queryRisk : ℕ → ℝ := fun n =>
    (n : ℝ)⁻¹ ^ 2 * ((n : ℝ) * Matrix.trace (categoricalCovariance q.val))
  let noiseRisk : ℕ → ℝ := fun n =>
    (n : ℝ)⁻¹ ^ 2 *
      ∑ j : Fin d, ∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw
        (ε n j) (dpTruncatedLaplaceRadius (ε n j) (δ n j))
  have hquery' : Tendsto (fun n => a n * queryRisk n)
      atTop (𝓝 0) := by
    simpa [queryRisk, mul_assoc] using hquery
  have hnoise' : Tendsto (fun n => a n * noiseRisk n)
      atTop (𝓝 C) := by
    simpa [noiseRisk, mul_assoc] using hnoise
  have htrace : 0 ≤ Matrix.trace (categoricalCovariance q.val) := by
    exact (categoricalCovariance_posDef q.val q.property.1 q.property.2).posSemidef.trace_nonneg
  let M : ∀ n : ℕ, Mechanism X (E d) n := fun n =>
    if hn : 0 < n then
      (categoricalCountVectorMeanTruncatedLaplaceRelease (d := d) (n := n)
        (ε n) (δ n) (hε n) (hδ n)).mapRecords f₀ hf₀
    else
      Mechanism.deterministic (fun _ : Dataset X n => q.val) measurable_const
  have hM : ∀ n : ℕ,
      IsApproxDP (M n) (approxDPBudgetFin d (ε n) (δ n)).1
        (approxDPBudgetFin d (ε n) (δ n)).2 := by
    intro n
    by_cases hn : 0 < n
    · simp only [M, dite_eq_left hn]
      have hbase :=
        isApproxDP_categoricalCountVectorTruncatedLaplaceRelease_of_delta_le_half
          (d := d) (n := n) (ε n) (δ n) (hε n) (hδ n) (hδhalf n)
      have hmean : IsApproxDP
          (categoricalCountVectorMeanTruncatedLaplaceRelease (d := d) (n := n)
            (ε n) (δ n) (hε n) (hδ n))
          (approxDPBudgetFin d (ε n) (δ n)).1
          (approxDPBudgetFin d (ε n) (δ n)).2 := by
        exact IsApproxDP.postprocess _ hbase
          (fun z : E d => (n : ℝ)⁻¹ • z) (by fun_prop)
      apply Mechanism.mapRecords_isApproxDP
        _ f₀ hf₀
        (by
          rw [approxDPBudgetFin_fst]
          exact Finset.sum_nonneg (fun j _ => (hε n j).le))
        (approxDPBudgetFin_nonneg_delta d (ε n) (δ n)
          (fun j => (hδ n j).le))
      exact hmean
    · simp only [M, dite_eq_right hn]
      exact isApproxDP_constant q.val _ _
        (by
          rw [approxDPBudgetFin_fst]
          exact Finset.sum_nonneg (fun j _ => (hε n j).le))
        (approxDPBudgetFin_nonneg_delta d (ε n) (δ n)
          (fun j => (hδ n j).le))
  have hRisk : ∀ n (u : Unit), u ∈ ({()} : Set Unit) →
      mechanismRisk (M n) (iidLaw P n)
          (fun z => quadraticLoss (ContinuousLinearMap.id ℝ (E d))
            q.val z) ≤
        ENNReal.ofReal (queryRisk n) + ENNReal.ofReal (noiseRisk n) := by
    intro n u hu
    have hu' : u = () := by simpa using hu
    subst u
    by_cases hn : 0 < n
    · have hmap : mechanismRisk (M n) (iidLaw P n)
          (fun z : E d => ENNReal.ofReal (‖z - q.val‖ ^ 2)) =
        mechanismRisk
          (categoricalCountVectorMeanTruncatedLaplaceRelease (d := d) (n := n)
            (ε n) (δ n) (hε n) (hδ n))
          (iidLaw (categoricalLaw q) n)
          (fun z : E d => ENNReal.ofReal (‖z - q.val‖ ^ 2)) := by
        simp only [M, dite_eq_left hn]
        have hout : iidOutputLaw
              ((categoricalCountVectorMeanTruncatedLaplaceRelease (d := d) (n := n)
                (ε n) (δ n) (hε n) (hδ n)).mapRecords f₀ hf₀) P =
            iidOutputLaw
              (categoricalCountVectorMeanTruncatedLaplaceRelease (d := d) (n := n)
                (ε n) (δ n) (hε n) (hδ n)) (P.map f₀) := by
          change
            ((categoricalCountVectorMeanTruncatedLaplaceRelease (d := d) (n := n)
                (ε n) (δ n) (hε n) (hδ n)).mapRecords f₀ hf₀).kernel ∘ₘ iidLaw P n =
              (categoricalCountVectorMeanTruncatedLaplaceRelease (d := d) (n := n)
                (ε n) (δ n) (hε n) (hδ n)).kernel ∘ₘ iidLaw (P.map f₀) n
          exact Mechanism.mapRecords_iidLaw _ P f₀ hf₀
        calc
          mechanismRisk
              ((categoricalCountVectorMeanTruncatedLaplaceRelease (d := d) (n := n)
                (ε n) (δ n) (hε n) (hδ n)).mapRecords f₀ hf₀)
              (iidLaw P n)
              (fun z : E d => ENNReal.ofReal (‖z - q.val‖ ^ 2)) =
              ∫⁻ z, ENNReal.ofReal (‖z - q.val‖ ^ 2) ∂
                iidOutputLaw
                  ((categoricalCountVectorMeanTruncatedLaplaceRelease (d := d)
                    (n := n) (ε n) (δ n) (hε n) (hδ n)).mapRecords f₀ hf₀) P :=
            mechanismRisk_iidOutputLaw _ _ _ (by fun_prop)
          _ = ∫⁻ z, ENNReal.ofReal (‖z - q.val‖ ^ 2) ∂
                iidOutputLaw
                  (categoricalCountVectorMeanTruncatedLaplaceRelease (d := d)
                    (n := n) (ε n) (δ n) (hε n) (hδ n)) (P.map f₀) := by
            rw [hout]
          _ = mechanismRisk
                (categoricalCountVectorMeanTruncatedLaplaceRelease (d := d)
                  (n := n) (ε n) (δ n) (hε n) (hδ n))
                (iidLaw (P.map f₀) n)
                (fun z : E d => ENNReal.ofReal (‖z - q.val‖ ^ 2)) :=
            (mechanismRisk_iidOutputLaw _ _ _ (by fun_prop)).symm
          _ = mechanismRisk
                (categoricalCountVectorMeanTruncatedLaplaceRelease (d := d)
                  (n := n) (ε n) (δ n) (hε n) (hδ n))
                (iidLaw (categoricalLaw q) n)
                (fun z : E d => ENNReal.ofReal (‖z - q.val‖ ^ 2)) := by
            rw [hLaw₀]
      have hformula := categoricalCountVectorMeanTruncatedLaplaceRelease_iidRisk
        (n := n) q (ε n) (δ n) (hε n) (hδ n) hn
      have hsum :
          (∑ j : Fin d, ENNReal.ofReal
            (∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw
              (ε n j) (dpTruncatedLaplaceRadius (ε n j) (δ n j)))) =
            ENNReal.ofReal (∑ j : Fin d, ∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw
              (ε n j) (dpTruncatedLaplaceRadius (ε n j) (δ n j))) := by
        rw [ENNReal.ofReal_sum_of_nonneg]
        intro j hj
        exact integral_nonneg (fun x => sq_nonneg x)
      have hsplit :
          ENNReal.ofReal ((n : ℝ)⁻¹ ^ 2) *
              (ENNReal.ofReal ((n : ℝ) *
                Matrix.trace (categoricalCovariance q.val)) +
                ∑ j : Fin d, ENNReal.ofReal
                  (∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw
                    (ε n j) (dpTruncatedLaplaceRadius (ε n j) (δ n j)))) =
            ENNReal.ofReal (queryRisk n) + ENNReal.ofReal (noiseRisk n) := by
        rw [hsum]
        rw [mul_add, ← ENNReal.ofReal_mul (sq_nonneg ((n : ℝ)⁻¹)),
          ← ENNReal.ofReal_mul (sq_nonneg ((n : ℝ)⁻¹))]
      have htotal :
          mechanismRisk (M n) (iidLaw P n)
              (fun z : E d => ENNReal.ofReal (‖z - q.val‖ ^ 2)) =
            ENNReal.ofReal (queryRisk n) + ENNReal.ofReal (noiseRisk n) := by
        rw [hmap, hformula, hsplit]
      exact le_of_eq (by
        simpa [quadraticLoss, ContinuousLinearMap.id_apply,
          real_inner_self_eq_norm_sq] using htotal)
    · have hzero : mechanismRisk (M n) (iidLaw P n)
          (fun z : E d => ENNReal.ofReal (‖z - q.val‖ ^ 2)) = 0 := by
        simp only [M, dite_eq_right hn]
        rw [mechanismRisk_deterministic _ measurable_const _ _ (by fun_prop)]
        simp
      have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
      subst n
      exact le_of_eq (by
        simpa [quadraticLoss, ContinuousLinearMap.id_apply,
          real_inner_self_eq_norm_sq, queryRisk, noiseRisk] using hzero)
  have hbridge := approxDP_finiteHistogram_profile_attainment_bridge
    (fun _ : Unit => P) (fun _ : Unit => q.val)
    (fun n => (approxDPBudgetFin d (ε n) (δ n)).1)
    (fun n => (approxDPBudgetFin d (ε n) (δ n)).2)
    (ContinuousLinearMap.id ℝ (E d))
    (fun _ : ℕ => ({()} : Set Unit)) (fun _ : ℕ => ({()} : Set Unit))
    a queryRisk noiseRisk C M (fun _ : ℕ => fun z : E d => z)
    (fun _ : ℕ => measurable_id) hM
    (fun _ => Subset.rfl)
    (fun n => by
      exact mul_nonneg (sq_nonneg (n : ℝ)⁻¹)
        (mul_nonneg (Nat.cast_nonneg n) htrace))
    (fun n => by
      exact mul_nonneg (sq_nonneg (n : ℝ)⁻¹)
        (Finset.sum_nonneg (fun j _ => integral_nonneg (fun x => sq_nonneg x))))
    ha hRisk hquery' hnoise'
  refine ⟨c₀, hc₀, ?_, ?_, ?_, hbridge⟩
  · simpa [f₀] using hposCells
  · exact hchannel
  · exact hprofile

/-! ## One finite histogram certificate -/

/- A single positive-sample histogram release is useful independently of the
   asymptotic bridge above.  The conjunction below keeps the privacy witness
   and its exact source-space risk identity together, so later uniformity
   arguments cannot accidentally use different mechanisms for the two parts. -/
theorem categoricalCountVectorMeanTruncatedLaplaceRelease_mapRecords_isApproxDP_and_iidRisk
    {X : Type*} {d n : ℕ} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P]
    (f : X → Option (Fin d)) (hf : Measurable f)
    (q : CategoricalParameter d) (hLaw : P.map f = categoricalLaw q)
    (ε δ : Fin d → ℝ)
    (hε : ∀ j, 0 < ε j) (hδ : ∀ j, 0 < δ j)
    (hδhalf : ∀ j, δ j ≤ 1 / 2) (hn : 0 < n) :
    IsApproxDP
        ((categoricalCountVectorMeanTruncatedLaplaceRelease (d := d) (n := n)
          ε δ hε hδ).mapRecords f hf)
        (approxDPBudgetFin d ε δ).1 (approxDPBudgetFin d ε δ).2 ∧
      mechanismRisk
          ((categoricalCountVectorMeanTruncatedLaplaceRelease (d := d) (n := n)
            ε δ hε hδ).mapRecords f hf)
          (iidLaw P n)
          (fun z : E d => quadraticLoss (ContinuousLinearMap.id ℝ (E d)) q.val z) =
        ENNReal.ofReal ((n : ℝ)⁻¹ ^ 2) *
          (ENNReal.ofReal ((n : ℝ) * Matrix.trace (categoricalCovariance q.val)) +
            ∑ j : Fin d, ENNReal.ofReal
              (∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw (ε j)
                (dpTruncatedLaplaceRadius (ε j) (δ j)))) := by
  have hbase :=
    isApproxDP_categoricalCountVectorTruncatedLaplaceRelease_of_delta_le_half
      (d := d) (n := n) ε δ hε hδ hδhalf
  have hmean :
      IsApproxDP
        (categoricalCountVectorMeanTruncatedLaplaceRelease (d := d) (n := n)
          ε δ hε hδ)
        (approxDPBudgetFin d ε δ).1 (approxDPBudgetFin d ε δ).2 := by
    exact IsApproxDP.postprocess _ hbase
      (fun z : E d => (n : ℝ)⁻¹ • z) (by fun_prop)
  have hprivacy :
      IsApproxDP
        ((categoricalCountVectorMeanTruncatedLaplaceRelease (d := d) (n := n)
          ε δ hε hδ).mapRecords f hf)
        (approxDPBudgetFin d ε δ).1 (approxDPBudgetFin d ε δ).2 := by
    apply Mechanism.mapRecords_isApproxDP
      _ f hf
      (by
        rw [approxDPBudgetFin_fst]
        exact Finset.sum_nonneg (fun j _ => (hε j).le))
      (approxDPBudgetFin_nonneg_delta d ε δ (fun j => (hδ j).le))
    exact hmean
  refine ⟨hprivacy, ?_⟩
  have hout :
      iidOutputLaw
          ((categoricalCountVectorMeanTruncatedLaplaceRelease (d := d) (n := n)
            ε δ hε hδ).mapRecords f hf) P =
        iidOutputLaw
          (categoricalCountVectorMeanTruncatedLaplaceRelease (d := d) (n := n)
            ε δ hε hδ) (P.map f) := by
    change
      ((categoricalCountVectorMeanTruncatedLaplaceRelease (d := d) (n := n)
          ε δ hε hδ).mapRecords f hf).kernel ∘ₘ iidLaw P n =
        (categoricalCountVectorMeanTruncatedLaplaceRelease (d := d) (n := n)
          ε δ hε hδ).kernel ∘ₘ iidLaw (P.map f) n
    exact Mechanism.mapRecords_iidLaw _ P f hf
  have hRisk :
      mechanismRisk
          ((categoricalCountVectorMeanTruncatedLaplaceRelease (d := d) (n := n)
            ε δ hε hδ).mapRecords f hf)
          (iidLaw P n)
          (fun z : E d => ENNReal.ofReal (‖z - q.val‖ ^ 2)) =
        mechanismRisk
          (categoricalCountVectorMeanTruncatedLaplaceRelease (d := d) (n := n)
            ε δ hε hδ)
          (iidLaw (categoricalLaw q) n)
          (fun z : E d => ENNReal.ofReal (‖z - q.val‖ ^ 2)) := by
    calc
      mechanismRisk
          ((categoricalCountVectorMeanTruncatedLaplaceRelease (d := d) (n := n)
            ε δ hε hδ).mapRecords f hf)
          (iidLaw P n)
          (fun z : E d => ENNReal.ofReal (‖z - q.val‖ ^ 2)) =
          ∫⁻ z, ENNReal.ofReal (‖z - q.val‖ ^ 2) ∂
            iidOutputLaw
              ((categoricalCountVectorMeanTruncatedLaplaceRelease (d := d)
                (n := n) ε δ hε hδ).mapRecords f hf) P :=
        mechanismRisk_iidOutputLaw _ _ _ (by fun_prop)
      _ = ∫⁻ z, ENNReal.ofReal (‖z - q.val‖ ^ 2) ∂
            iidOutputLaw
              (categoricalCountVectorMeanTruncatedLaplaceRelease (d := d)
                (n := n) ε δ hε hδ) (P.map f) := by
        rw [hout]
      _ = mechanismRisk
            (categoricalCountVectorMeanTruncatedLaplaceRelease (d := d)
              (n := n) ε δ hε hδ)
            (iidLaw (P.map f) n)
            (fun z : E d => ENNReal.ofReal (‖z - q.val‖ ^ 2)) :=
          (mechanismRisk_iidOutputLaw _ _ _ (by fun_prop)).symm
      _ = mechanismRisk
            (categoricalCountVectorMeanTruncatedLaplaceRelease (d := d)
              (n := n) ε δ hε hδ)
            (iidLaw (categoricalLaw q) n)
            (fun z : E d => ENNReal.ofReal (‖z - q.val‖ ^ 2)) := by
        rw [hLaw]
  simp only [quadraticLoss, ContinuousLinearMap.id_apply,
    real_inner_self_eq_norm_sq]
  rw [hRisk, categoricalCountVectorMeanTruncatedLaplaceRelease_iidRisk
    (n := n) q ε δ hε hδ hn]

/-! ## Partitions selected from the model -/

namespace C1DensityScoreModel

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ} {U : Set (E p)}

/-- For the manuscript's `L¹`-C¹ density-score model and an interior center, the
finite partition and its categorical law are selected from the model alone, and
the concrete normalized truncated-Laplace release then gives a source-space
minimax `limsup` upper bound for every admissible budget sequence.

Only the model, the center, and the partition accuracy occur in the selection, so
the partition does not depend on the budget sequence or on any candidate profile
kernel.  The dimension `d` is chosen by the model, which is why the budget
sequences are indexed by the resulting `d`; the two normalized limits remain
explicit hypotheses, exactly as in the finite-alphabet accounting of the
manuscript.  The conclusion is a `limsup` upper bound for a singleton parameter,
not the projective efficiency equality. -/
theorem exists_categoricalCountVectorMeanTruncatedLaplace_attainment_of_center
    (M : C1DensityScoreModel μ U) (θ₀ : U) {acc : ℝ} (hacc : 0 < acc) :
    ∃ (d : ℕ) (f : X → Option (Fin d)) (hf : Measurable f)
      (q : CategoricalParameter d),
      (∀ c, M.centerLaw θ₀ (f ⁻¹' {c}) ≠ 0) ∧
      (M.centerLaw θ₀).map f = categoricalLaw q ∧
      M.partitionResidual (fun c => f ⁻¹' {c})
        (fun c => hf (measurableSet_singleton c)) θ₀ < acc ∧
      ∀ (ε δ : ℕ → Fin d → ℝ) (a : ℕ → ℝ) (C : ℝ),
        (∀ n j, 0 < ε n j) → (∀ n j, 0 < δ n j) → (∀ n j, δ n j ≤ 1 / 2) →
        (∀ᶠ n in atTop, 0 < n) → (∀ n, 0 ≤ a n) →
        Tendsto (fun n => a n * (n : ℝ)⁻¹ ^ 2 *
          ((n : ℝ) * Matrix.trace (categoricalCovariance q.val)))
          atTop (𝓝 0) →
        Tendsto (fun n => a n * (n : ℝ)⁻¹ ^ 2 *
          ∑ j : Fin d, ∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw
            (ε n j) (dpTruncatedLaplaceRadius (ε n j) (δ n j)))
          atTop (𝓝 C) →
        limsup (fun n : ℕ => ENNReal.ofReal (a n) *
          approxDPMinimaxRisk
            (fun _ : Unit => M.centerLaw θ₀) (fun _ : Unit => q.val) n
            (approxDPBudgetFin d (ε n) (δ n)).1
            (approxDPBudgetFin d (ε n) (δ n)).2
            (ContinuousLinearMap.id ℝ (E d))
            ({()} : Set Unit)) atTop ≤
          ENNReal.ofReal C := by
  classical
  obtain ⟨d, f, hf, hpos, ⟨q, hLaw⟩, hres⟩ :=
    M.exists_option_positive_partition_categorical_of_center θ₀ hacc
  refine ⟨d, f, hf, q, hpos, hLaw, hres, ?_⟩
  intro ε δ a C hε hδ hδhalf hposn ha hquery hnoise
  haveI : IsProbabilityMeasure (M.centerLaw θ₀) := M.probability θ₀
  obtain ⟨_, _, _, _, _, hlim⟩ :=
    exists_mergeNullCells_categoricalCountVectorMeanTruncatedLaplace_minimax_limsup_le
      (P := M.centerLaw θ₀) f hf q hLaw ε δ a C hε hδ hδhalf hposn ha hquery hnoise
  exact hlim

end C1DensityScoreModel

end FormalDP

end
