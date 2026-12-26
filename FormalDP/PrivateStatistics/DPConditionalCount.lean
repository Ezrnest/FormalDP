import FormalDP.PrivateStatistics.DPCountProfileLimit
import FormalDP.Probability.Kernels
import FormalDP.Probability.CountGeometry
import FormalDP.PrivateStatistics.DPCountReadout
import FormalDP.PrivateStatistics.CompactProfileSelection
import FormalDP.PrivateStatistics.ApproximateDPTV
import FormalDP.PrivateStatistics.DPExperimentTV

/-!
# Conditional outputs at deterministic Bernoulli counts

Shortest count-replacement paths retain finite group privacy and give a
uniform linear TV bound. Common compact subsequences and dense profile
extensions concern deterministic count inputs, before averaging over a
sampling law. Numerical profile limits are parameters here; the paper layer
constructs them from the actual budget sequence.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace FormalDP

variable {d : ℕ} {Y : Type*} [MeasurableSpace Y]

theorem Mechanism.countReadoutChannel_chain_bound
    {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    [Fintype X] [MeasurableSingletonClass X] [DecidableEq X]
    {n : ℕ} (M : Mechanism X Y n) (f : Y → Z) (hf : Measurable f)
    {ε δ : ℝ} (hM : IsApproxDP M ε δ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    {c c' : DatasetCountProfile X n} {r : ℕ}
    (hpath : CountProfileReach c c' r)
    (A : Set Z) (hA : MeasurableSet A) :
    M.countReadoutChannel f hf c A ≤
      approxDPFactor ε ^ r * M.countReadoutChannel f hf c' A +
        approxDPDefect δ * approxDPGeom (approxDPFactor ε) r := by
  induction hpath with
  | refl c => simp
  | @step c c' c'' r hcc htail ih =>
      have hfirst := M.countReadoutChannel_isApproxDP f hf hε hδ hM c c' hcc A hA
      calc
        M.countReadoutChannel f hf c A ≤
            approxDPFactor ε * M.countReadoutChannel f hf c' A +
              approxDPDefect δ := hfirst
        _ ≤ approxDPFactor ε *
              (approxDPFactor ε ^ r * M.countReadoutChannel f hf c'' A +
                approxDPDefect δ * approxDPGeom (approxDPFactor ε) r) +
              approxDPDefect δ := by
          exact add_le_add (mul_le_mul_right ih _) le_rfl
        _ = approxDPFactor ε ^ (r + 1) * M.countReadoutChannel f hf c'' A +
              approxDPDefect δ * approxDPGeom (approxDPFactor ε) (r + 1) := by
          simp only [pow_succ, approxDPGeom_succ, mul_add]
          ring

theorem intNatAbs_sub_of_le (a b : ℕ) (hab : a ≤ b) :
    Int.natAbs ((a : ℤ) - b) = b - a := by
  have hnon : (0 : ℤ) ≤ (b : ℤ) - a := by omega
  have habs : ((Int.natAbs ((b : ℤ) - a) : ℕ) : ℤ) =
      (b : ℤ) - a := Int.natAbs_of_nonneg hnon
  have hcast : ((b - a : ℕ) : ℤ) = (b : ℤ) - a := by
    exact_mod_cast (Nat.cast_sub (R := ℤ) hab)
  have heq : (Int.natAbs ((b : ℤ) - a) : ℤ) = ((b - a : ℕ) : ℤ) :=
    habs.trans hcast.symm
  have habs' : Int.natAbs ((b : ℤ) - a) = b - a := by
    exact_mod_cast heq
  rw [show (a : ℤ) - b = -((b : ℤ) - a) by ring,
    Int.natAbs_neg, habs']

theorem intNatAbs_sub_of_ge (a b : ℕ) (hba : b ≤ a) :
    Int.natAbs ((a : ℤ) - b) = a - b := by
  rw [show (a : ℤ) - b = -((b : ℤ) - a) by ring,
    Int.natAbs_neg, intNatAbs_sub_of_le b a hba]

theorem Mechanism.countReadoutChannel_probabilityTV_le_adjacent
    {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    [Fintype X] [MeasurableSingletonClass X]
    {n : ℕ} (M : Mechanism X Y n) (f : Y → Z) (hf : Measurable f)
    {ε δ : ℝ} (hM : IsApproxDP M ε δ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    {c c' : DatasetCountProfile X n} (hcc : CountAdjacent c c') :
    probabilityTV (M.countReadoutChannel f hf c)
        (M.countReadoutChannel f hf c') ≤
      ENNReal.ofReal (Real.exp ε - 1 + δ) := by
  letI : IsProbabilityMeasure (M.countChannel c) := by infer_instance
  letI : IsProbabilityMeasure (M.countChannel c') := by infer_instance
  letI : IsProbabilityMeasure (Measure.map f (M.countChannel c)) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  letI : IsProbabilityMeasure (Measure.map f (M.countChannel c')) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  calc
    probabilityTV (M.countReadoutChannel f hf c)
          (M.countReadoutChannel f hf c') ≤
        probabilityTV (Measure.map f (M.countChannel c))
          (Measure.map f (M.countChannel c')) := by
      simpa only [Mechanism.countReadoutChannel_apply] using
        (le_refl (probabilityTV (Measure.map f (M.countChannel c))
          (Measure.map f (M.countChannel c'))))
    _ ≤ probabilityTV (M.countChannel c) (M.countChannel c') :=
      probabilityTV_map_le (M.countChannel c) (M.countChannel c') f hf
    _ ≤ ENNReal.ofReal (Real.exp ε - 1 + δ) :=
      (M.countChannel_probabilityTV_le hε hδ hM c c' hcc)

theorem Mechanism.countReadoutChannel_probabilityTV_le_of_reach
    {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    [Fintype X] [MeasurableSingletonClass X] [DecidableEq X]
    {n : ℕ} (M : Mechanism X Y n) (f : Y → Z) (hf : Measurable f)
    {ε δ : ℝ} (hM : IsApproxDP M ε δ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    {c c' : DatasetCountProfile X n} {r : ℕ}
    (hpath : CountProfileReach c c' r) :
    probabilityTV (M.countReadoutChannel f hf c)
        (M.countReadoutChannel f hf c') ≤
      ENNReal.ofReal ((r : ℝ) * (Real.exp ε - 1 + δ)) := by
  have hg : 0 ≤ Real.exp ε - 1 + δ := by
    exact add_nonneg (sub_nonneg.mpr (Real.one_le_exp hε)) hδ
  induction hpath with
  | refl c => rw [probabilityTV_self]; simp
  | @step c c' c'' r hcc htail ih =>
      have hfirst := M.countReadoutChannel_probabilityTV_le_adjacent f hf
        hM hε hδ hcc
      calc
        probabilityTV (M.countReadoutChannel f hf c)
              (M.countReadoutChannel f hf c'') ≤
            probabilityTV (M.countReadoutChannel f hf c)
              (M.countReadoutChannel f hf c') +
              probabilityTV (M.countReadoutChannel f hf c')
                (M.countReadoutChannel f hf c'') :=
          probabilityTV_triangle _ _ _
        _ ≤ ENNReal.ofReal (Real.exp ε - 1 + δ) +
              ENNReal.ofReal ((r : ℝ) * (Real.exp ε - 1 + δ)) :=
          add_le_add hfirst ih
        _ = ENNReal.ofReal (((r + 1 : ℕ) : ℝ) *
              (Real.exp ε - 1 + δ)) := by
          rw [← ENNReal.ofReal_add hg (mul_nonneg (by positivity) hg)]
          congr 1
          push_cast
          ring

/-- Compatibility specialization of the finite-alphabet replacement bound. -/
theorem Mechanism.countReadoutChannel_probabilityTV_le_of_bool_reach
    {Z : Type*} [MeasurableSpace Z]
    {n : ℕ} (M : Mechanism Bool Y n) (f : Y → Z) (hf : Measurable f)
    {ε δ : ℝ} (hM : IsApproxDP M ε δ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    {c c' : DatasetCountProfile Bool n} {r : ℕ}
    (hpath : CountProfileReach c c' r) :
    probabilityTV (M.countReadoutChannel f hf c)
        (M.countReadoutChannel f hf c') ≤
      ENNReal.ofReal ((r : ℝ) * (Real.exp ε - 1 + δ)) :=
  M.countReadoutChannel_probabilityTV_le_of_reach f hf hM hε hδ hpath

theorem Mechanism.countReadoutChannel_probabilityTV_le_bool_distance
    {Z : Type*} [MeasurableSpace Z]
    {n : ℕ} (M : Mechanism Bool Y n) (f : Y → Z) (hf : Measurable f)
    {ε δ : ℝ} (hM : IsApproxDP M ε δ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (c c' : DatasetCountProfile Bool n) :
    probabilityTV (M.countReadoutChannel f hf c)
        (M.countReadoutChannel f hf c') ≤
      ENNReal.ofReal
        ((recordContractionFactor ε 1 ^
            Int.natAbs ((c.val true : ℤ) - c'.val true)).toReal - 1 +
          (recordContractionDefect ε δ 1
            (Int.natAbs ((c.val true : ℤ) - c'.val true))).toReal) := by
  let r : ℕ := Int.natAbs ((c.val true : ℤ) - c'.val true)
  let cc : ℝ≥0∞ := approxDPFactor ε ^ r
  let dd : ℝ≥0∞ := approxDPDefect δ * approxDPGeom (approxDPFactor ε) r
  have hc : 1 ≤ cc := by
    dsimp [cc]
    exact one_le_pow₀ (approxDPFactor_ge_one hε)
  have hc_top : cc ≠ ∞ := by
    dsimp [cc]
    exact ENNReal.pow_ne_top (by simp [approxDPFactor])
  have hd_top : dd ≠ ∞ := by
    dsimp [dd]
    apply ENNReal.mul_ne_top (by simp [approxDPDefect])
    rw [approxDPGeom_eq_sum]
    rw [ENNReal.sum_ne_top]
    intro j hj
    exact ENNReal.pow_ne_top (by simp [approxDPFactor])
  have hPQ : ∀ A : Set Z, MeasurableSet A →
      M.countReadoutChannel f hf c A ≤
        cc * M.countReadoutChannel f hf c' A + dd := by
    intro A hA
    simpa [cc, dd, r] using
      M.countReadoutChannel_chain_bound f hf hM hε hδ
        (countProfileReach_bool_shortest c c') A hA
  have hQP : ∀ A : Set Z, MeasurableSet A →
      M.countReadoutChannel f hf c' A ≤
        cc * M.countReadoutChannel f hf c A + dd := by
    intro A hA
    have hrev := M.countReadoutChannel_chain_bound f hf hM hε hδ
      (countProfileReach_bool_shortest c' c) A hA
    have hr : Int.natAbs ((c'.val true : ℤ) - c.val true) = r := by
      dsimp [r]
      rw [show (c'.val true : ℤ) - c.val true =
        -((c.val true : ℤ) - c'.val true) by ring, Int.natAbs_neg]
    simpa [cc, dd, hr] using hrev
  have htv := probabilityTV_le_of_event_affine
    (M.countReadoutChannel f hf c) (M.countReadoutChannel f hf c') cc dd
    hc hc_top hd_top hPQ hQP
  simpa [cc, dd, r, recordContractionFactor_one,
    recordContractionDefect, approxDPFactor, approxDPDefect,
    approxDPGeom_eq_sum] using htv

theorem dpBernoulli_natAbs_sub_cast_eq_abs_sub (a b : ℕ) :
    (Int.natAbs ((a : ℤ) - b) : ℝ) = |(a : ℝ) - b| := by
  by_cases hab : a ≤ b
  · rw [intNatAbs_sub_of_le a b hab]
    have hreal : (a : ℝ) ≤ b := by exact_mod_cast hab
    rw [Nat.cast_sub (R := ℝ) hab, abs_of_nonpos (sub_nonpos.mpr hreal)]
    ring
  · have hba : b ≤ a := by omega
    rw [intNatAbs_sub_of_ge a b hba]
    have hreal : (b : ℝ) ≤ a := by exact_mod_cast hba
    rw [Nat.cast_sub (R := ℝ) hba, abs_of_nonneg (sub_nonneg.mpr hreal)]

theorem dpBernoulliScaledCount_distance_eq_gamma_mul_natAbs
    {p₀ : ℝ} {γ : ℕ → ℝ} {n : ℕ}
    (c c' : DatasetCountProfile Bool n) (hγ : 0 ≤ γ n) :
    |dpBernoulliScaledCount p₀ γ n c -
        dpBernoulliScaledCount p₀ γ n c'| =
      γ n * (Int.natAbs ((c.val true : ℤ) - c'.val true) : ℝ) := by
  have hsub :
      dpBernoulliScaledCount p₀ γ n c -
          dpBernoulliScaledCount p₀ γ n c' =
        γ n * ((c.val true : ℝ) - c'.val true) := by
    simp [dpBernoulliScaledCount]
    ring
  rw [hsub, abs_mul, abs_of_nonneg hγ,
    ← dpBernoulli_natAbs_sub_cast_eq_abs_sub]

theorem Mechanism.countReadoutChannel_probabilityTV_toReal_le_scaled_distance
    {n : ℕ} (M : Mechanism Bool Y n) (f : Y → (Fin d → ℝ))
    (hf : Measurable f) {p₀ ε δ : ℝ}
    (hM : IsApproxDP M ε δ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (c c' : DatasetCountProfile Bool n) :
    (probabilityTV (M.countReadoutChannel f hf c)
      (M.countReadoutChannel f hf c')).toReal ≤
      |dpBernoulliScaledCount p₀ (fun _ => Real.exp ε - 1 + δ) n c -
        dpBernoulliScaledCount p₀ (fun _ => Real.exp ε - 1 + δ) n c'| := by
  let r : ℕ := Int.natAbs ((c.val true : ℤ) - c'.val true)
  let g : ℝ := Real.exp ε - 1 + δ
  have hg : 0 ≤ g := by
    dsimp [g]
    exact add_nonneg (sub_nonneg.mpr (Real.one_le_exp hε)) hδ
  have htv := M.countReadoutChannel_probabilityTV_le_of_bool_reach f hf
    hM hε hδ (countProfileReach_bool_shortest c c')
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top htv
  rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) hg)] at hreal
  calc
    (probabilityTV (M.countReadoutChannel f hf c)
        (M.countReadoutChannel f hf c')).toReal ≤ (r : ℝ) * g := by
      simpa [r, g] using hreal
    _ = g * (r : ℝ) := by ring
    _ = |dpBernoulliScaledCount p₀ (fun _ => g) n c -
        dpBernoulliScaledCount p₀ (fun _ => g) n c'| :=
      (dpBernoulliScaledCount_distance_eq_gamma_mul_natAbs
        (p₀ := p₀) (γ := fun _ => g) c c' hg).symm

def conditionalCountLaw
    {I : Type*} (M : ∀ n : ℕ, Mechanism Bool Y n)
    (f : ℕ → Y → (Fin d → ℝ))
    (hf : ∀ _n, Measurable (f _n))
    (C : I → ∀ n : ℕ, DatasetCountProfile Bool n)
    (i : I) (n : ℕ) : ProbabilityMeasure (OnePoint (Fin d → ℝ)) :=
  onePointMap
    ⟨M n |>.countReadoutChannel (f n) (hf n) (C i n), by infer_instance⟩

theorem conditionalCountLaw_event_le_of_bool_distance_approx
    {I : Type*} [Countable I] [PseudoMetricSpace I]
    (M : ∀ n : ℕ, Mechanism Bool Y n)
    (f : ℕ → Y → (Fin d → ℝ))
    (hf : ∀ _n, Measurable (f _n))
    (C : ∀ i : I, ∀ n : ℕ, DatasetCountProfile Bool n)
    (ε δ : ℕ → ℝ)
    (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (i j : I) (n : ℕ)
    (A : Set (OnePoint (Fin d → ℝ))) (hA : MeasurableSet A) :
    (conditionalCountLaw M f hf C i n : Measure (OnePoint (Fin d → ℝ))) A ≤
      approxDPFactor (ε n) ^
          Int.natAbs (((C i n).val true : ℤ) - (C j n).val true) *
        (conditionalCountLaw M f hf C j n : Measure (OnePoint (Fin d → ℝ))) A +
      approxDPDefect (δ n) * approxDPGeom (approxDPFactor (ε n))
        (Int.natAbs (((C i n).val true : ℤ) - (C j n).val true)) := by
  let r : ℕ := Int.natAbs (((C i n).val true : ℤ) - (C j n).val true)
  let μi : ProbabilityMeasure (Fin d → ℝ) :=
    ⟨M n |>.countReadoutChannel (f n) (hf n) (C i n), by infer_instance⟩
  let μj : ProbabilityMeasure (Fin d → ℝ) :=
    ⟨M n |>.countReadoutChannel (f n) (hf n) (C j n), by infer_instance⟩
  have hbase : ∀ B : Set (Fin d → ℝ), MeasurableSet B →
      (μi : Measure (Fin d → ℝ)) B ≤
        approxDPFactor (ε n) ^ r * (μj : Measure (Fin d → ℝ)) B +
          approxDPDefect (δ n) * approxDPGeom (approxDPFactor (ε n)) r := by
    intro B hB
    have hbound := (M n).countReadoutChannel_chain_bound (f n) (hf n)
      (hM n) (hε n) (hδ n)
      (countProfileReach_bool_shortest (C i n) (C j n)) B hB
    simpa [μi, μj, r] using hbound
  have hcompact := onePointMap_affine_le μi μj
    (approxDPFactor (ε n) ^ r)
    (approxDPDefect (δ n) * approxDPGeom (approxDPFactor (ε n)) r)
    hbase A hA
  simpa [conditionalCountLaw, μi, μj, r] using hcompact

theorem conditionalCountLaw_event_le_of_shortest
    {I : Type*} [Countable I] [PseudoMetricSpace I]
    (M : ∀ n : ℕ, Mechanism Bool Y n)
    (f : ℕ → Y → (Fin d → ℝ))
    (hf : ∀ _n, Measurable (f _n))
    (C : ∀ i : I, ∀ n : ℕ, DatasetCountProfile Bool n)
    (ε δ : ℕ → ℝ)
    (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (i j : I) (n : ℕ)
    (A : Set (OnePoint (Fin d → ℝ))) (hA : MeasurableSet A) :
    (conditionalCountLaw M f hf C i n : Measure (OnePoint (Fin d → ℝ))) A ≤
      recordContractionFactor (ε n) 1 ^
          Int.natAbs (((C i n).val true : ℤ) - (C j n).val true) *
        (conditionalCountLaw M f hf C j n : Measure (OnePoint (Fin d → ℝ))) A +
      recordContractionDefect (ε n) (δ n) 1
        (Int.natAbs (((C i n).val true : ℤ) - (C j n).val true)) := by
  let r : ℕ := Int.natAbs (((C i n).val true : ℤ) - (C j n).val true)
  let μi : ProbabilityMeasure (Fin d → ℝ) :=
    ⟨M n |>.countReadoutChannel (f n) (hf n) (C i n), by infer_instance⟩
  let μj : ProbabilityMeasure (Fin d → ℝ) :=
    ⟨M n |>.countReadoutChannel (f n) (hf n) (C j n), by infer_instance⟩
  have hbase : ∀ B : Set (Fin d → ℝ), MeasurableSet B →
      (μi : Measure (Fin d → ℝ)) B ≤
        recordContractionFactor (ε n) 1 ^ r *
            (μj : Measure (Fin d → ℝ)) B +
          recordContractionDefect (ε n) (δ n) 1 r := by
    intro B hB
    have hbound := (M n).countReadoutChannel_chain_bound (f n) (hf n)
      (hM n) (hε n) (hδ n)
      (countProfileReach_bool_shortest (C i n) (C j n)) B hB
    simpa [μi, μj, r, recordContractionDefect, recordContractionFactor_one,
      approxDPFactor, approxDPDefect, approxDPGeom_eq_sum] using hbound
  have hcompact := onePointMap_affine_le μi μj
    (recordContractionFactor (ε n) 1 ^ r)
    (recordContractionDefect (ε n) (δ n) 1 r)
    hbase A hA
  simpa [conditionalCountLaw, μi, μj, r] using hcompact

theorem exists_common_conditional_count_profile_subseq_onePoint
    {I : Type*} [Countable I] [PseudoMetricSpace I]
    (κ₀ : ℝ) (M : ∀ n : ℕ, Mechanism Bool Y n)
    (f : ℕ → Y → (Fin d → ℝ))
    (hf : ∀ _n, Measurable (f _n))
    (C : I → ∀ n : ℕ, DatasetCountProfile Bool n)
    (ε δ : ℕ → ℝ)
    (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hc : ∀ i j, Tendsto (fun n =>
      recordContractionFactor (ε n) 1 ^
        Int.natAbs (((C i n).val true : ℤ) - (C j n).val true)) atTop
      (𝓝 (profileFactor κ₀ (dist i j))))
    (hb : ∀ i j, Tendsto (fun n =>
      recordContractionDefect (ε n) (δ n) 1
        (Int.natAbs (((C i n).val true : ℤ) - (C j n).val true))) atTop
      (𝓝 (profileDefect κ₀ (dist i j)))) :
    ∃ u : ℕ → ℕ, StrictMono u ∧
      ∃ law : I → ProbabilityMeasure (OnePoint (Fin d → ℝ)),
        (∀ i, Tendsto
          ((fun n => conditionalCountLaw M f hf C i n) ∘ u)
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
  let μ : I → ℕ → ProbabilityMeasure (OnePoint (Fin d → ℝ)) :=
    fun i n => conditionalCountLaw M f hf C i n
  let c : I → I → ℕ → ℝ≥0∞ := fun i j n =>
    recordContractionFactor (ε n) 1 ^
      Int.natAbs (((C i n).val true : ℤ) - (C j n).val true)
  let b : I → I → ℕ → ℝ≥0∞ := fun i j n =>
    recordContractionDefect (ε n) (δ n) 1
      (Int.natAbs (((C i n).val true : ℤ) - (C j n).val true))
  have hineq : ∀ i j, ∀ᶠ n in atTop,
      ∀ A : Set (OnePoint (Fin d → ℝ)), MeasurableSet A →
        (μ i n : Measure (OnePoint (Fin d → ℝ))) A ≤
          c i j n * (μ j n : Measure (OnePoint (Fin d → ℝ))) A + b i j n := by
    intro i j
    filter_upwards [] with n A hA
    have h := conditionalCountLaw_event_le_of_shortest
      (M := M) (f := f) (hf := hf) (C := C) (ε := ε) (δ := δ)
      hM hε hδ i j n A hA
    simpa [μ, c, b] using h
  obtain ⟨u, hu, law, hweak, hprofile⟩ :=
    exists_common_profile_subseq_of_eventually_affine κ₀ μ c b hc hb hineq
  refine ⟨u, hu, law, ?_, hprofile⟩
  intro i
  simpa [μ, Function.comp_def] using hweak i

theorem exists_common_conditional_count_profile_subseq_dense_kernel
    {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {D : Set E} (hD : D.Countable) (hDense : Dense D)
    (κ₀ : ℝ) (hκ : 0 ≤ κ₀) (hκ1 : κ₀ ≤ 1)
    (M : ∀ n : ℕ, Mechanism Bool Y n)
    (f : ℕ → Y → (Fin d → ℝ))
    (hf : ∀ _n, Measurable (f _n))
    (C : D → ∀ n : ℕ, DatasetCountProfile Bool n)
    (ε δ : ℕ → ℝ)
    (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hc : ∀ i j, Tendsto (fun n =>
      recordContractionFactor (ε n) 1 ^
        Int.natAbs (((C i n).val true : ℤ) - (C j n).val true)) atTop
      (𝓝 (profileFactor κ₀ (dist (i : E) (j : E)))))
    (hb : ∀ i j, Tendsto (fun n =>
      recordContractionDefect (ε n) (δ n) 1
        (Int.natAbs (((C i n).val true : ℤ) - (C j n).val true))) atTop
      (𝓝 (profileDefect κ₀ (dist (i : E) (j : E))))) :
    ∃ u : ℕ → ℕ, StrictMono u ∧
      ∃ law : D → ProbabilityMeasure (OnePoint (Fin d → ℝ)),
        (∀ i, Tendsto
          ((fun n => conditionalCountLaw M f hf C i n) ∘ u)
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
  let μ : D → ℕ → ProbabilityMeasure (OnePoint (Fin d → ℝ)) :=
    fun i n => conditionalCountLaw M f hf C i n
  let c : D → D → ℕ → ℝ≥0∞ := fun i j n =>
    recordContractionFactor (ε n) 1 ^
      Int.natAbs (((C i n).val true : ℤ) - (C j n).val true)
  let b : D → D → ℕ → ℝ≥0∞ := fun i j n =>
    recordContractionDefect (ε n) (δ n) 1
      (Int.natAbs (((C i n).val true : ℤ) - (C j n).val true))
  have hineq : ∀ i j, ∀ᶠ n in atTop,
      ∀ A : Set (OnePoint (Fin d → ℝ)), MeasurableSet A →
        (μ i n : Measure (OnePoint (Fin d → ℝ))) A ≤
          c i j n * (μ j n : Measure (OnePoint (Fin d → ℝ))) A + b i j n := by
    intro i j
    filter_upwards [] with n A hA
    have h := conditionalCountLaw_event_le_of_shortest
      (M := M) (f := f) (hf := hf) (C := C) (ε := ε) (δ := δ)
      hM hε hδ i j n A hA
    simpa [μ, c, b] using h
  obtain ⟨u, hu, law, hweak, K, hK⟩ :=
    exists_common_profile_subseq_dense_kernel hD hDense κ₀ hκ hκ1 μ c b
      (fun i j => by simpa [c] using hc i j)
      (fun i j => by simpa [b] using hb i j) hineq
  refine ⟨u, hu, law, ?_, K, hK⟩
  intro i
  simpa [μ, Function.comp_def] using hweak i


theorem dpBernoulliScaledCount_measurableEmbedding
    (p₀ γ : ℝ) (hγ : γ ≠ 0) (n : ℕ) :
    MeasurableEmbedding (fun c : DatasetCountProfile Bool n =>
      dpBernoulliScaledCount p₀ (fun _ => γ) n c) := by
  refine ⟨?_, measurable_of_countable _, ?_⟩
  · intro c c' h
    have htrue : c.val true = c'.val true := by
      dsimp [dpBernoulliScaledCount] at h
      have heq := (mul_left_cancel₀ hγ h)
      have hcast : (c.val true : ℝ) = (c'.val true : ℝ) := by linarith
      exact_mod_cast hcast
    apply Subtype.ext
    funext b
    cases b with
    | true => exact htrue
    | false =>
        have hc := dpBernoulli_countProfile_sum c
        have hc' := dpBernoulli_countProfile_sum c'
        omega
  · intro s _hs
    exact (Set.toFinite _).measurableSet

theorem exists_bernoulli_scaled_count_kernel
    {Y : Type*} [MeasurableSpace Y] {d n : ℕ}
    (M : Mechanism Bool Y n) (f : Y → (Fin d → ℝ)) (hf : Measurable f)
    (p₀ γ : ℝ) (hγ : γ ≠ 0) :
    ∃ L : Kernel ℝ (OnePoint (Fin d → ℝ)), IsMarkovKernel L ∧
      (∀ c : DatasetCountProfile Bool n,
        L (dpBernoulliScaledCount p₀ (fun _ => γ) n c) =
          (M.countReadoutChannel f hf c).map (fun z : Fin d → ℝ => (z : OnePoint (Fin d → ℝ)))) ∧
      (∀ P : Measure Bool,
        L ∘ₘ (iidCountLaw P n).map
          (dpBernoulliScaledCount p₀ (fun _ => γ) n) =
        ((M.countReadoutChannel f hf).map
          (fun z : Fin d → ℝ => (z : OnePoint (Fin d → ℝ)))) ∘ₘ iidCountLaw P n) := by
  let K := (M.countReadoutChannel f hf).map
    (fun z : Fin d → ℝ => (z : OnePoint (Fin d → ℝ)))
  have hcoe : Measurable (fun z : Fin d → ℝ => (z : OnePoint (Fin d → ℝ))) :=
    OnePoint.continuous_coe.measurable
  letI : IsMarkovKernel K := Kernel.IsMarkovKernel.map _ hcoe
  obtain ⟨L, hL, hfiber, hmix⟩ := exists_kernel_extension_of_measurableEmbedding
    (dpBernoulliScaledCount p₀ (fun _ => γ) n)
    (dpBernoulliScaledCount_measurableEmbedding p₀ γ hγ n) K
  refine ⟨L, hL, ?_, fun P => hmix (iidCountLaw P n)⟩
  intro c
  simpa [K, Kernel.map_apply _ hcoe] using hfiber c

theorem bernoulli_scaled_count_kernel_probabilityTV_le
    {Y : Type*} [MeasurableSpace Y] {d n : ℕ}
    (M : Mechanism Bool Y n) (f : Y → (Fin d → ℝ)) (hf : Measurable f)
    (p₀ ε δ : ℝ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hM : IsApproxDP M ε δ)
    (L : Kernel ℝ (OnePoint (Fin d → ℝ))) [IsMarkovKernel L]
    (hL : ∀ c : DatasetCountProfile Bool n,
      L (dpBernoulliScaledCount p₀ (fun _ => Real.exp ε - 1 + δ) n c) =
        (M.countReadoutChannel f hf c).map
          (fun z : Fin d → ℝ => (z : OnePoint (Fin d → ℝ))))
    (x y : ℝ)
    (hx : x ∈ Set.range (dpBernoulliScaledCount p₀ (fun _ => Real.exp ε - 1 + δ) n))
    (hy : y ∈ Set.range (dpBernoulliScaledCount p₀ (fun _ => Real.exp ε - 1 + δ) n)) :
    (probabilityTV (L x) (L y)).toReal ≤ dist x y := by
  obtain ⟨c, rfl⟩ := hx
  obtain ⟨c', rfl⟩ := hy
  simp only [hL]
  have hmap := probabilityTV_map_le (M.countReadoutChannel f hf c)
    (M.countReadoutChannel f hf c')
    (fun z : Fin d → ℝ => (z : OnePoint (Fin d → ℝ)))
    OnePoint.continuous_coe.measurable
  have hfinite := ne_top_of_le_ne_top ENNReal.one_ne_top
    (probabilityTV_le_one (M.countReadoutChannel f hf c) (M.countReadoutChannel f hf c'))
  exact (ENNReal.toReal_mono hfinite hmap).trans (by
    simpa only [Real.dist_eq] using
      M.countReadoutChannel_probabilityTV_toReal_le_scaled_distance f hf hM hε hδ
        (p₀ := p₀) c c')

theorem compactified_countReadoutChannel_iidLaw
    {Y : Type*} [MeasurableSpace Y] {d n : ℕ}
    (M : Mechanism Bool Y n) (f : Y → (Fin d → ℝ)) (hf : Measurable f)
    (P : Measure Bool) [IsProbabilityMeasure P] :
    ((M.countReadoutChannel f hf).map
      (fun z : Fin d → ℝ => (z : OnePoint (Fin d → ℝ)))) ∘ₘ iidCountLaw P n =
    ((M.postprocess f hf).kernel ∘ₘ iidLaw P n).map
      (fun z : Fin d → ℝ => (z : OnePoint (Fin d → ℝ))) := by
  rw [← Measure.map_comp _ _ OnePoint.continuous_coe.measurable,
    M.countReadoutChannel_iidLaw f hf P]

end FormalDP
