import FormalDP.PrivateStatistics.ApproximateDPTV
import FormalDP.PrivateStatistics.CompactProfileSelection
import FormalDP.PrivateStatistics.DPExperimentReduction
import FormalDP.Probability.CountLattice
import FormalDP.Probability.OnePointLaws
import Mathlib.Probability.Distributions.Bernoulli

/-!
# PrivateStatistics / Bernoulli count-profile limits

This file contains the concrete finite-alphabet input needed before a
Bernoulli approximate-DP limit can be used.  It is deliberately below the
paper layer: the budget and risk normalizations are parameters of the final
theorems, while this module supplies the count lattice, its scaled geometry,
and common compact-output profile selection for the count channel after
mixing under a Bernoulli sampling law. The latter selection retains explicit
record-contraction factor and defect limits; it is not a conditional
deterministic-count kernel limit.

The selected count profiles are genuine attainable profiles.  In particular,
the construction below does not assume a limiting kernel or a preselected
family of output laws.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology BigOperators

namespace FormalDP

/-! ## Bernoulli laws and the two-cell lattice -/

/-- Bernoulli probability on `Bool`, with the true atom having mass `p`. -/
def dpBernoulliProbability (p : Set.Ioo (0 : ℝ) 1) : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false
    ⟨p, p.2.1.le, p.2.2.le⟩

instance dpBernoulliProbability_isProbability (p : Set.Ioo (0 : ℝ) 1) :
    IsProbabilityMeasure (dpBernoulliProbability p) := by
  unfold dpBernoulliProbability
  infer_instance

/-- The closed two-cell simplex with success probability `p`. -/
def dpBernoulliSimplex (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    FiniteProbabilitySimplex 1 :=
  ⟨fun i => if i = 0 then 1 - p else p, by
    intro i
    fin_cases i <;> simp [hp, hp1]
    , by
      rw [Fin.sum_univ_two]
      simp⟩

@[simp] theorem dpBernoulliSimplex_zero
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    (dpBernoulliSimplex p hp hp1).val (0 : Fin 2) = 1 - p := by
  simp [dpBernoulliSimplex]

@[simp] theorem dpBernoulliSimplex_one
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    (dpBernoulliSimplex p hp hp1).val (1 : Fin 2) = p := by
  simp [dpBernoulliSimplex]

/-- Convert the canonical `Fin 2` lattice counts to `Bool` counts. -/
private def dpBernoulliLatticeCounts (p : ℝ) (n : ℕ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) : Bool → ℕ :=
  fun b => countLatticeCounts 1 n
    (dpBernoulliSimplex p hp hp1).val (finTwoEquiv.symm b)

private theorem dpBernoulliLatticeCounts_sum (p : ℝ) (n : ℕ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ b : Bool, dpBernoulliLatticeCounts p n hp hp1 b = n := by
  unfold dpBernoulliLatticeCounts
  rw [Equiv.sum_comp finTwoEquiv.symm]
  simpa [dpBernoulliSimplex] using
    (countLatticeCounts_sum
      (p := (dpBernoulliSimplex p hp hp1).val)
      (dpBernoulliSimplex p hp hp1).property.1
      (dpBernoulliSimplex p hp hp1).property.2)

private theorem datasetCounts_comp_equiv
    {X Y : Type*} [Fintype X] [Fintype Y] {n : ℕ}
    (e : X ≃ Y) (S : Dataset X n) (y : Y) :
    datasetCounts (e ∘ S) y = datasetCounts S (e.symm y) := by
  classical
  unfold datasetCounts
  apply Fintype.card_congr
  exact (Equiv.refl (Fin n)).subtypeEquiv (fun i => by
    constructor
    · intro h
      have h' := congrArg e.symm h
      simpa [Function.comp_def] using h'
    · intro h
      change S i = e.symm y at h
      calc
        (e ∘ S) i = e (S i) := rfl
        _ = e (e.symm y) := congrArg e h
        _ = y := e.apply_symm_apply y)

private def dpBoolProfileOfFinTwo
    {n : ℕ} (cp : DatasetCountProfile (Fin 2) n) :
    DatasetCountProfile Bool n :=
  datasetCountProfile (finTwoEquiv ∘ countRepresentative cp)

private theorem dpBoolProfileOfFinTwo_val
    {n : ℕ} (cp : DatasetCountProfile (Fin 2) n) :
    (dpBoolProfileOfFinTwo cp).val =
      fun b => cp.val (finTwoEquiv.symm b) := by
  classical
  funext b
  change datasetCounts (finTwoEquiv ∘ countRepresentative cp) b = _
  rw [datasetCounts_comp_equiv]
  rw [countRepresentative_counts]

/-- The canonical attainable profile for a Bernoulli probability. -/
def dpBernoulliLatticeProfile (p : ℝ) (n : ℕ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) : DatasetCountProfile Bool n := by
  let c : Fin 2 → ℕ :=
    fun i => dpBernoulliLatticeCounts p n hp hp1 (finTwoEquiv i)
  have hsum : ∑ i : Fin 2, c i = n := by
    rw [Fin.sum_univ_two]
    change dpBernoulliLatticeCounts p n hp hp1 (finTwoEquiv 0) +
      dpBernoulliLatticeCounts p n hp hp1 (finTwoEquiv 1) = n
    rw [show finTwoEquiv 0 = false by decide,
      show finTwoEquiv 1 = true by decide]
    simpa [add_comm] using dpBernoulliLatticeCounts_sum p n hp hp1
  exact dpBoolProfileOfFinTwo (Classical.choose
    (exists_datasetCountProfile_of_sum c hsum))

theorem dpBernoulliLatticeProfile_val (p : ℝ) (n : ℕ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    (dpBernoulliLatticeProfile p n hp hp1).val =
      dpBernoulliLatticeCounts p n hp hp1 := by
  let c : Fin 2 → ℕ :=
    fun i => dpBernoulliLatticeCounts p n hp hp1 (finTwoEquiv i)
  have hsum : ∑ i : Fin 2, c i = n := by
    rw [Fin.sum_univ_two]
    change dpBernoulliLatticeCounts p n hp hp1 (finTwoEquiv 0) +
      dpBernoulliLatticeCounts p n hp hp1 (finTwoEquiv 1) = n
    rw [show finTwoEquiv 0 = false by decide,
      show finTwoEquiv 1 = true by decide]
    simpa [add_comm] using dpBernoulliLatticeCounts_sum p n hp hp1
  have hcp := Classical.choose_spec
    (exists_datasetCountProfile_of_sum c hsum)
  rw [show dpBernoulliLatticeProfile p n hp hp1 =
      dpBoolProfileOfFinTwo (Classical.choose
        (exists_datasetCountProfile_of_sum c hsum)) by rfl]
  rw [dpBoolProfileOfFinTwo_val]
  funext b
  calc
    (Classical.choose (exists_datasetCountProfile_of_sum c hsum)).val
        (finTwoEquiv.symm b) = c (finTwoEquiv.symm b) :=
      congrFun hcp (finTwoEquiv.symm b)
    _ = dpBernoulliLatticeCounts p n hp hp1 b := by
      dsimp [c]
      rw [finTwoEquiv.apply_symm_apply]

theorem dpBernoulliLatticeProfile_true_frequency_error
    {p : ℝ} {n : ℕ} (hn : 0 < n) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    |p - (dpBernoulliLatticeProfile p n hp hp1).val true / (n : ℝ)| ≤
      1 / (n : ℝ) := by
  have happrox := countLatticeApproximation (m := 1) hn
    (dpBernoulliSimplex p hp hp1)
  have hlast := happrox.2.2 (Fin.last 1)
  rw [dpBernoulliLatticeProfile_val, dpBernoulliLatticeCounts]
  have htrue : finTwoEquiv.symm true = Fin.last 1 := by decide
  rw [htrue]
  simpa [dpBernoulliSimplex] using hlast

theorem dpBernoulliLatticeProfile_false_frequency_error
    {p : ℝ} {n : ℕ} (hn : 0 < n) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    |(1 - p) - (dpBernoulliLatticeProfile p n hp hp1).val false / (n : ℝ)| ≤
      1 / (n : ℝ) := by
  have happrox := countLatticeApproximation (m := 1) hn
    (dpBernoulliSimplex p hp hp1)
  have hzero := happrox.2.2 (0 : Fin 2)
  rw [dpBernoulliLatticeProfile_val, dpBernoulliLatticeCounts]
  have hfalse : finTwoEquiv.symm false = (0 : Fin 2) := by decide
  rw [hfalse]
  simpa [dpBernoulliSimplex] using hzero

/-! ## Exact count geometry for the binary profile -/

theorem dpBernoulli_countProfile_sum (c : DatasetCountProfile Bool n) :
    c.val true + c.val false = n := by
  have h := countProfile_sum c
  simpa [Fintype.sum_bool] using h

theorem dpBernoulli_countProfileHalfL1_eq_true_difference
    (c c' : DatasetCountProfile Bool n) :
    countProfileHalfL1 c c' = |(c.val true : ℝ) - c'.val true| := by
  have hc := dpBernoulli_countProfile_sum c
  have hc' := dpBernoulli_countProfile_sum c'
  unfold countProfileHalfL1
  simp only [Fintype.sum_bool]
  have hfalse :
      (c.val false : ℝ) - c'.val false =
        -((c.val true : ℝ) - c'.val true) := by
    have hcr := congrArg (fun z : ℕ => (z : ℝ)) hc
    have hcr' := congrArg (fun z : ℕ => (z : ℝ)) hc'
    norm_num at hcr hcr'
    linarith
  rw [hfalse, abs_neg]
  ring

/-! ## Scaled lattice representatives -/

/-- The scaled success count associated with a count profile. -/
def dpBernoulliScaledCount (p₀ : ℝ) (γ : ℕ → ℝ) (n : ℕ)
    (c : DatasetCountProfile Bool n) : ℝ :=
  γ n * ((c.val true : ℝ) - (n : ℝ) * p₀)

/-- A rounded profile for a real scaled input `x`.  The two inequalities are
kept as arguments so every returned profile is visibly attainable. -/
def dpBernoulliScaledLatticeProfile
    (p₀ : ℝ) (τ : ℕ → ℝ) (x : ℝ) (n : ℕ)
    (hp : 0 ≤ p₀ + x / τ n) (hp1 : p₀ + x / τ n ≤ 1) :
    DatasetCountProfile Bool n :=
  dpBernoulliLatticeProfile (p₀ + x / τ n) n hp hp1

theorem dpBernoulliScaledCount_lattice_error
    {p₀ : ℝ} {γ τ : ℕ → ℝ} {x : ℝ} {n : ℕ}
    (hn : 0 < n) (hτγ : τ n = (n : ℝ) * γ n)
    (hγ : 0 < γ n) (hp : 0 ≤ p₀ + x / τ n) (hp1 : p₀ + x / τ n ≤ 1) :
    |dpBernoulliScaledCount p₀ γ n
        (dpBernoulliScaledLatticeProfile p₀ τ x n hp hp1) - x| ≤ γ n := by
  have he := dpBernoulliLatticeProfile_true_frequency_error hn hp hp1
  have hτne : τ n ≠ 0 := by
    rw [hτγ]
    positivity
  have hγne : γ n ≠ 0 := ne_of_gt hγ
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hfreq :
      |p₀ + x / τ n -
        (dpBernoulliScaledLatticeProfile p₀ τ x n hp hp1).val true / (n : ℝ)| ≤
        1 / (n : ℝ) := he
  have hstate :
      dpBernoulliScaledCount p₀ γ n
          (dpBernoulliScaledLatticeProfile p₀ τ x n hp hp1) - x =
        γ n * ((dpBernoulliScaledLatticeProfile p₀ τ x n hp hp1).val true -
          (n : ℝ) * (p₀ + x / τ n)) := by
    unfold dpBernoulliScaledCount
    rw [hτγ]
    field_simp [hτne, hnR, hγne]
    ring
  rw [hstate]
  rw [abs_mul]
  have hcount :
      |((dpBernoulliScaledLatticeProfile p₀ τ x n hp hp1).val true : ℝ) -
          (n : ℝ) * (p₀ + x / τ n)| ≤ 1 := by
    have hnRpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hrel :
        |((dpBernoulliScaledLatticeProfile p₀ τ x n hp hp1).val true : ℝ) -
            (n : ℝ) * (p₀ + x / τ n)| =
          (n : ℝ) * |p₀ + x / τ n -
            (dpBernoulliScaledLatticeProfile p₀ τ x n hp hp1).val true /
              (n : ℝ)| := by
      calc
        |((dpBernoulliScaledLatticeProfile p₀ τ x n hp hp1).val true : ℝ) -
            (n : ℝ) * (p₀ + x / τ n)| =
            |(n : ℝ) * (((dpBernoulliScaledLatticeProfile p₀ τ x n hp hp1).val true : ℝ) /
              (n : ℝ) - (p₀ + x / τ n))| := by
          congr 1
          field_simp [hnR]
        _ = (n : ℝ) * |((dpBernoulliScaledLatticeProfile p₀ τ x n hp hp1).val true : ℝ) /
              (n : ℝ) - (p₀ + x / τ n)| := by
          rw [abs_mul, abs_of_pos hnRpos]
        _ = (n : ℝ) * |p₀ + x / τ n -
              (dpBernoulliScaledLatticeProfile p₀ τ x n hp hp1).val true /
                (n : ℝ)| := by rw [abs_sub_comm]
    rw [hrel]
    calc
      (n : ℝ) * |p₀ + x / τ n -
          (dpBernoulliScaledLatticeProfile p₀ τ x n hp hp1).val true /
            (n : ℝ)| ≤ (n : ℝ) * (1 / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hfreq hnRpos.le
      _ = 1 := by field_simp [hnR]
  calc
    |γ n| * |((dpBernoulliScaledLatticeProfile p₀ τ x n hp hp1).val true : ℝ) -
        (n : ℝ) * (p₀ + x / τ n)| ≤ γ n * 1 := by
      rw [abs_of_pos hγ]
      exact mul_le_mul_of_nonneg_left hcount hγ.le
    _ = γ n := by ring

/-! ## Actual count-channel output laws -/

/-- The compactified output law after mixing the count channel under the
Bernoulli iid count law. -/
noncomputable def dpBernoulliCountOutputLaw
    {d n : ℕ} (M : Mechanism Bool (Fin d → ℝ) n)
    (p : Set.Ioo (0 : ℝ) 1) :
    ProbabilityMeasure (OnePoint (Fin d → ℝ)) :=
  onePointMap
    ⟨M.countChannel ∘ₘ iidCountLaw (dpBernoulliProbability p) n, by
      infer_instance⟩

theorem dpBernoulliCountOutputLaw_mixed_record_event_le
    {d n : ℕ} (M : Mechanism Bool (Fin d → ℝ) n)
    {p q : Set.Ioo (0 : ℝ) 1} {ε δ : ℝ}
    (hM : IsApproxDP M ε δ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (B : Set (OnePoint (Fin d → ℝ))) (hB : MeasurableSet B) :
    (dpBernoulliCountOutputLaw M p : Measure (OnePoint (Fin d → ℝ))) B ≤
      recordContractionFactor ε
          (probabilityTV (dpBernoulliProbability p)
            (dpBernoulliProbability q)).toReal ^ n *
        (dpBernoulliCountOutputLaw M q : Measure (OnePoint (Fin d → ℝ))) B +
      recordContractionDefect ε δ
        (probabilityTV (dpBernoulliProbability p)
          (dpBernoulliProbability q)).toReal n := by
  let P : Measure Bool := dpBernoulliProbability p
  let Q : Measure Bool := dpBernoulliProbability q
  let μp : ProbabilityMeasure (Fin d → ℝ) :=
    ⟨M.countChannel ∘ₘ iidCountLaw P n, by infer_instance⟩
  let μq : ProbabilityMeasure (Fin d → ℝ) :=
    ⟨M.countChannel ∘ₘ iidCountLaw Q n, by infer_instance⟩
  have hfinite : ∀ A : Set (Fin d → ℝ), MeasurableSet A →
      (μp : Measure (Fin d → ℝ)) A ≤
        recordContractionFactor ε (probabilityTV P Q).toReal ^ n *
            (μq : Measure (Fin d → ℝ)) A +
          recordContractionDefect ε δ (probabilityTV P Q).toReal n := by
    intro A hA
    have hbase := mixedIID_record_event_le P Q M hM hε hδ A hA
    change (M.countChannel ∘ₘ iidCountLaw P n) A ≤
      recordContractionFactor ε (probabilityTV P Q).toReal ^ n *
          (M.countChannel ∘ₘ iidCountLaw Q n) A +
        recordContractionDefect ε δ (probabilityTV P Q).toReal n
    rw [M.countChannel_iidLaw P, M.countChannel_iidLaw Q]
    simpa [μp, μq, P, Q, mixedIIDLaw, iidLaw] using hbase
  have hcompact := onePointMap_affine_le μp μq
    (recordContractionFactor ε (probabilityTV P Q).toReal ^ n)
    (recordContractionDefect ε δ (probabilityTV P Q).toReal n)
    hfinite B hB
  simpa [dpBernoulliCountOutputLaw, P, Q, μp, μq] using hcompact

/-! ## One-record Bernoulli distance and the scaled lattice limit -/

theorem dpBernoulliProbability_probabilityTV
    (p q : Set.Ioo (0 : ℝ) 1) :
    probabilityTV (dpBernoulliProbability p) (dpBernoulliProbability q) =
      ENNReal.ofReal |p.val - q.val| := by
  have htrue :
      (dpBernoulliProbability p).real {true} -
        (dpBernoulliProbability q).real {true} = p.val - q.val := by
    rw [Measure.real_def, Measure.real_def]
    rw [dpBernoulliProbability, dpBernoulliProbability]
    rw [ProbabilityTheory.bernoulliMeasure_apply _ (measurableSet_singleton true),
      ProbabilityTheory.bernoulliMeasure_apply _ (measurableSet_singleton true)]
    simp [Set.mem_singleton_iff]
  have hfalse :
      (dpBernoulliProbability p).real {false} -
        (dpBernoulliProbability q).real {false} = q.val - p.val := by
    rw [Measure.real_def, Measure.real_def]
    rw [dpBernoulliProbability, dpBernoulliProbability]
    rw [ProbabilityTheory.bernoulliMeasure_apply _ (measurableSet_singleton false),
      ProbabilityTheory.bernoulliMeasure_apply _ (measurableSet_singleton false)]
    simp [Set.mem_singleton_iff]
  apply le_antisymm
  · unfold probabilityTV
    apply iSup_le
    intro A
    apply iSup_le
    intro hA
    by_cases ht : true ∈ A <;> by_cases hf : false ∈ A
    · have hAu : A = Set.univ := by
        ext x
        cases x <;> simp [ht, hf]
      rw [hAu, probReal_univ, probReal_univ]
      simp
    · have hAu : A = ({true} : Set Bool) := by
        ext x
        cases x <;> simp [ht, hf]
      rw [hAu, htrue]
    · have hAu : A = ({false} : Set Bool) := by
        ext x
        cases x <;> simp [ht, hf]
      rw [hAu, hfalse]
      simp only [abs_sub_comm]
      exact le_rfl
    · have hAu : A = (∅ : Set Bool) := by
        ext x
        cases x <;> simp [ht, hf]
      rw [hAu]
      simp [Measure.real_def]
  · rw [← htrue]
    exact probabilityTV_event_le _ _ {true} (measurableSet_singleton true)

theorem dpBernoulliProbability_probabilityTV_toReal
    (p q : Set.Ioo (0 : ℝ) 1) :
    (probabilityTV (dpBernoulliProbability p)
      (dpBernoulliProbability q)).toReal = |p.val - q.val| := by
  rw [dpBernoulliProbability_probabilityTV,
    ENNReal.toReal_ofReal (abs_nonneg _)]

/-- The scaled one-record TV coordinate is eventually exactly the distance of
the target scaled states.  This is the finite Bernoulli input law used by the
record contraction profile. -/
theorem dpBernoulli_scaled_probabilityTV_eq_distance_eventually
    {τ : ℕ → ℝ} {p₀ x y : ℝ}
    (px py : ℕ → Set.Ioo (0 : ℝ) 1)
    (hpx : ∀ᶠ n in atTop, (px n).val = p₀ + x / τ n)
    (hpy : ∀ᶠ n in atTop, (py n).val = p₀ + y / τ n)
    (hτpos : ∀ᶠ n in atTop, 0 < τ n) :
    ∀ᶠ n in atTop,
      τ n * (probabilityTV (dpBernoulliProbability (px n))
        (dpBernoulliProbability (py n))).toReal = |x - y| := by
  filter_upwards [hpx, hpy, hτpos] with n hpxn hpyn hτn
  rw [dpBernoulliProbability_probabilityTV_toReal, hpxn, hpyn]
  have hτne : τ n ≠ 0 := ne_of_gt hτn
  have harg : p₀ + x / τ n - (p₀ + y / τ n) = (x - y) / τ n := by
    field_simp [hτne]
    ring
  rw [harg, abs_div, abs_of_pos hτn]
  field_simp [hτne]

/-- Any two rounded scaled Bernoulli counts have the desired limiting distance
once their individual lattice errors vanish. -/
theorem dpBernoulliScaledCount_distance_tendsto_of_errors
    {γ : ℕ → ℝ} {p₀ x y : ℝ}
    (cx cy : ∀ n : ℕ, DatasetCountProfile Bool n)
    (hγ : Tendsto γ atTop (𝓝 0))
    (hx : ∀ᶠ n in atTop,
      |dpBernoulliScaledCount p₀ γ n (cx n) - x| ≤ γ n)
    (hy : ∀ᶠ n in atTop,
      |dpBernoulliScaledCount p₀ γ n (cy n) - y| ≤ γ n) :
    Tendsto
      (fun n => |dpBernoulliScaledCount p₀ γ n (cx n) -
        dpBernoulliScaledCount p₀ γ n (cy n)|) atTop (𝓝 |x - y|) := by
  have hcx : Tendsto (fun n => dpBernoulliScaledCount p₀ γ n (cx n))
      atTop (𝓝 x) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hγ ?_ ?_
    · filter_upwards [] with n
      exact dist_nonneg
    · filter_upwards [hx] with n hn
      simpa [Real.dist_eq, abs_sub_comm] using hn
  have hcy : Tendsto (fun n => dpBernoulliScaledCount p₀ γ n (cy n))
      atTop (𝓝 y) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hγ ?_ ?_
    · filter_upwards [] with n
      exact dist_nonneg
    · filter_upwards [hy] with n hn
      simpa [Real.dist_eq, abs_sub_comm] using hn
  have hsub : Tendsto
      (fun n => dpBernoulliScaledCount p₀ γ n (cx n) -
        dpBernoulliScaledCount p₀ γ n (cy n)) atTop (𝓝 (x - y)) := by
    simpa using hcx.sub hcy
  exact (continuous_abs.tendsto (x - y)).comp hsub

theorem dpBernoulliScaledCount_distance_tendsto_of_lattice
    {γ τ : ℕ → ℝ} {p₀ x y : ℝ}
    (cx cy : ∀ n : ℕ, DatasetCountProfile Bool n)
    (hγ : Tendsto γ atTop (𝓝 0))
    (hγpos : ∀ᶠ n in atTop, 0 < γ n)
    (hτγ : ∀ᶠ n in atTop, τ n = (n : ℝ) * γ n)
    (hx : ∀ᶠ n in atTop, 0 < n ∧
      0 ≤ p₀ + x / τ n ∧ p₀ + x / τ n ≤ 1)
    (hy : ∀ᶠ n in atTop, 0 < n ∧
      0 ≤ p₀ + y / τ n ∧ p₀ + y / τ n ≤ 1)
    (hcx : ∀ᶠ n in atTop, ∃ hp hp1,
      cx n = dpBernoulliScaledLatticeProfile p₀ τ x n hp hp1)
    (hcy : ∀ᶠ n in atTop, ∃ hp hp1,
      cy n = dpBernoulliScaledLatticeProfile p₀ τ y n hp hp1) :
    Tendsto
      (fun n => |dpBernoulliScaledCount p₀ γ n (cx n) -
        dpBernoulliScaledCount p₀ γ n (cy n)|) atTop (𝓝 |x - y|) := by
  apply dpBernoulliScaledCount_distance_tendsto_of_errors cx cy hγ
  · filter_upwards [hγpos, hτγ, hx, hcx] with n hγn hτn hxn hcxn
    rcases hcxn with ⟨hp, hp1, hcp⟩
    rw [hcp]
    exact dpBernoulliScaledCount_lattice_error hxn.1 hτn hγn hp hp1
  · filter_upwards [hγpos, hτγ, hy, hcy] with n hγn hτn hyn hcyn
    rcases hcyn with ⟨hp, hp1, hcp⟩
    rw [hcp]
    exact dpBernoulliScaledCount_lattice_error hyn.1 hτn hγn hp hp1

/-! ## Dense compact-output profile selection for actual count channels -/

theorem exists_common_dpBernoulli_count_profile_subseq_onePoint
    {I : Type*} [Countable I] [PseudoMetricSpace I]
    {d : ℕ} (κ₀ : ℝ)
    (P : I → ℕ → Set.Ioo (0 : ℝ) 1)
    (M : ∀ n : ℕ, Mechanism Bool (Fin d → ℝ) n)
    (ε δ : ℕ → ℝ)
    (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hc : ∀ i j, Tendsto (fun n =>
      recordContractionFactor (ε n)
        (probabilityTV (dpBernoulliProbability (P i n))
          (dpBernoulliProbability (P j n))).toReal ^ n) atTop
      (𝓝 (profileFactor κ₀ (dist i j))))
    (hb : ∀ i j, Tendsto (fun n =>
      recordContractionDefect (ε n) (δ n)
        (probabilityTV (dpBernoulliProbability (P i n))
          (dpBernoulliProbability (P j n))).toReal n) atTop
      (𝓝 (profileDefect κ₀ (dist i j)))) :
    ∃ u : ℕ → ℕ, StrictMono u ∧
      ∃ law : I → ProbabilityMeasure (OnePoint (Fin d → ℝ)),
        (∀ i, Tendsto
          ((fun n => dpBernoulliCountOutputLaw (M n) (P i n)) ∘ u)
          atTop (𝓝 (law i))) ∧
        (∀ i j A, MeasurableSet A →
          (law i : Measure (OnePoint (Fin d → ℝ))) A ≤
            profileFactor κ₀ (dist i j) *
                (law j : Measure (OnePoint (Fin d → ℝ))) A +
              profileDefect κ₀ (dist i j)) := by
  let m : MetricSpace (OnePoint (Fin d → ℝ)) :=
    TopologicalSpace.metrizableSpaceMetric (OnePoint (Fin d → ℝ))
  let htop : (inferInstance : TopologicalSpace (OnePoint (Fin d → ℝ))) =
      @UniformSpace.toTopologicalSpace (OnePoint (Fin d → ℝ))
        (@PseudoMetricSpace.toUniformSpace (OnePoint (Fin d → ℝ)) m.toPseudoMetricSpace) := by
    rfl
  letI : MetricSpace (OnePoint (Fin d → ℝ)) := m.replaceTopology htop
  let μ : I → ℕ → ProbabilityMeasure (OnePoint (Fin d → ℝ)) := fun i n =>
    dpBernoulliCountOutputLaw (M n) (P i n)
  let c : I → I → ℕ → ℝ≥0∞ := fun i j n =>
    recordContractionFactor (ε n)
      (probabilityTV (dpBernoulliProbability (P i n))
        (dpBernoulliProbability (P j n))).toReal ^ n
  let b : I → I → ℕ → ℝ≥0∞ := fun i j n =>
    recordContractionDefect (ε n) (δ n)
      (probabilityTV (dpBernoulliProbability (P i n))
        (dpBernoulliProbability (P j n))).toReal n
  have hineq : ∀ i j, ∀ᶠ n in atTop,
      ∀ A : Set (OnePoint (Fin d → ℝ)), MeasurableSet A →
        (μ i n : Measure (OnePoint (Fin d → ℝ))) A ≤
          c i j n * (μ j n : Measure (OnePoint (Fin d → ℝ))) A + b i j n := by
    intro i j
    filter_upwards [] with n A hA
    have h := dpBernoulliCountOutputLaw_mixed_record_event_le
      (M n) (p := P i n) (q := P j n) (hM n) (hε n) (hδ n) A hA
    simpa [μ, c, b] using h
  obtain ⟨u, hu, law, hweak, hprofile⟩ :=
    exists_common_profile_subseq_of_eventually_affine κ₀ μ c b hc hb hineq
  refine ⟨u, hu, law, ?_, hprofile⟩
  intro i
  simpa [μ, Function.comp_def] using hweak i

/-- Dense-input compactness for the mixed Bernoulli output laws. The input
index parametrizes Bernoulli sampling laws, not deterministic count values.
The record-contraction limits remain explicit hypotheses. -/
theorem exists_common_dpBernoulli_count_profile_subseq_dense_kernel
    {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {D : Set E} (hD : D.Countable) (hDense : Dense D)
    {d : ℕ} (κ₀ : ℝ) (hκ : 0 ≤ κ₀) (hκ1 : κ₀ ≤ 1)
    (P : D → ℕ → Set.Ioo (0 : ℝ) 1)
    (M : ∀ n : ℕ, Mechanism Bool (Fin d → ℝ) n)
    (ε δ : ℕ → ℝ)
    (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hc : ∀ i j, Tendsto (fun n =>
      recordContractionFactor (ε n)
        (probabilityTV (dpBernoulliProbability (P i n))
          (dpBernoulliProbability (P j n))).toReal ^ n) atTop
      (𝓝 (profileFactor κ₀ (dist (i : E) (j : E)))))
    (hb : ∀ i j, Tendsto (fun n =>
      recordContractionDefect (ε n) (δ n)
        (probabilityTV (dpBernoulliProbability (P i n))
          (dpBernoulliProbability (P j n))).toReal n) atTop
      (𝓝 (profileDefect κ₀ (dist (i : E) (j : E))))) :
    ∃ u : ℕ → ℕ, StrictMono u ∧
      ∃ law : D → ProbabilityMeasure (OnePoint (Fin d → ℝ)),
        (∀ i, Tendsto
          ((fun n => dpBernoulliCountOutputLaw (M n) (P i n)) ∘ u)
          atTop (𝓝 (law i))) ∧
        ∃ K : ProfileKernel κ₀ E (OnePoint (Fin d → ℝ)),
          ∀ i : D, K.kernel (i : E) = (law i : Measure (OnePoint (Fin d → ℝ))) := by
  letI : Countable D := hD
  let m : MetricSpace (OnePoint (Fin d → ℝ)) :=
    TopologicalSpace.metrizableSpaceMetric (OnePoint (Fin d → ℝ))
  let htop : (inferInstance : TopologicalSpace (OnePoint (Fin d → ℝ))) =
      @UniformSpace.toTopologicalSpace (OnePoint (Fin d → ℝ))
        (@PseudoMetricSpace.toUniformSpace (OnePoint (Fin d → ℝ)) m.toPseudoMetricSpace) := by
    rfl
  letI : MetricSpace (OnePoint (Fin d → ℝ)) := m.replaceTopology htop
  let μ : D → ℕ → ProbabilityMeasure (OnePoint (Fin d → ℝ)) := fun i n =>
    dpBernoulliCountOutputLaw (M n) (P i n)
  let c : D → D → ℕ → ℝ≥0∞ := fun i j n =>
    recordContractionFactor (ε n)
      (probabilityTV (dpBernoulliProbability (P i n))
        (dpBernoulliProbability (P j n))).toReal ^ n
  let b : D → D → ℕ → ℝ≥0∞ := fun i j n =>
    recordContractionDefect (ε n) (δ n)
      (probabilityTV (dpBernoulliProbability (P i n))
        (dpBernoulliProbability (P j n))).toReal n
  have hineq : ∀ i j, ∀ᶠ n in atTop,
      ∀ A : Set (OnePoint (Fin d → ℝ)), MeasurableSet A →
        (μ i n : Measure (OnePoint (Fin d → ℝ))) A ≤
          c i j n * (μ j n : Measure (OnePoint (Fin d → ℝ))) A + b i j n := by
    intro i j
    filter_upwards [] with n A hA
    have h := dpBernoulliCountOutputLaw_mixed_record_event_le
      (M n) (p := P i n) (q := P j n) (hM n) (hε n) (hδ n) A hA
    simpa [μ, c, b] using h
  obtain ⟨u, hu, law, hweak, K, hK⟩ :=
    exists_common_profile_subseq_dense_kernel hD hDense κ₀ hκ hκ1 μ c b
      (fun i j => by simpa [c] using hc i j)
      (fun i j => by simpa [b] using hb i j) hineq
  refine ⟨u, hu, law, ?_, K, hK⟩
  intro i
  simpa [μ, Function.comp_def] using hweak i

end FormalDP
