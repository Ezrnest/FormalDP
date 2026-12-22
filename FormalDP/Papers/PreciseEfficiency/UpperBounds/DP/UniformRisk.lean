import FormalDP.PrivateStatistics.Risk.ApproximateDPUniform
import FormalDP.PrivateStatistics.Risk.ApproximateDP
import FormalDP.Papers.PreciseEfficiency.Setup.DPScales

/-!
# Papers / PreciseEfficiency / UpperBounds / DP / UniformRisk

The centred uniform endpoint is the `κ = 0` branch of the finite-budget
approximate-DP release.  This module supplies the paper-level normalization
identities, while the underlying risk calculation remains in the shared
`PrivateStatistics` layer.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
namespace FormalDP

variable {X : Type*} [MeasurableSpace X] {m : ℕ}

/-- At a positive additive budget, the DP-normalized risk of a uniform release
splits exactly into the normalized query risk and the universal endpoint
constant `1/12`.  The finite query-risk hypothesis is explicit because the
underlying risk is extended-valued. -/
theorem uniformRelease_normalizedRisk_eq
    (P : Measure (Dataset X m)) [IsProbabilityMeasure P]
    (q : Dataset X m → ℝ) (hq : Measurable q) (θ δ : ℝ)
    (hδ : 0 < δ)
    (hquery : (∫⁻ S, ENNReal.ofReal ((q S - θ) ^ 2) ∂P) ≠ ⊤) :
    (dpGamma 0 δ) ^ 2 *
        (mechanismRisk (uniformRelease q hq (1 / δ)) P
          (fun z : ℝ => ENNReal.ofReal ((z - θ) ^ 2))).toReal =
      δ ^ 2 * (∫⁻ S, ENNReal.ofReal ((q S - θ) ^ 2) ∂P).toReal + 1 / 12 := by
  let C : ℝ≥0∞ := ENNReal.ofReal ((1 / δ) ^ 2 / 12)
  have hC : C ≠ ⊤ := by
    simp [C]
  have hEq := mechanismRisk_uniformRelease_additive P q hq θ (1 / δ)
  have htoReal :
      (mechanismRisk (uniformRelease q hq (1 / δ)) P
        (fun z : ℝ => ENNReal.ofReal ((z - θ) ^ 2))).toReal =
        (∫⁻ S, ENNReal.ofReal ((q S - θ) ^ 2) ∂P).toReal +
          ((1 / δ) ^ 2 / 12) := by
    rw [hEq, ENNReal.toReal_add hquery hC]
    rw [ENNReal.toReal_ofReal (by positivity)]
  rw [htoReal]
  norm_num [dpGamma]
  field_simp [ne_of_gt hδ]

/-- Constant queries remove the sampling term from the preceding identity.
This is the exact finite-budget risk formula for the uniform endpoint. -/
theorem uniformRelease_constant_normalizedRisk_eq
    (P : Measure (Dataset X m)) [IsProbabilityMeasure P]
    (θ δ : ℝ) (hδ : 0 < δ) :
    (dpGamma 0 δ) ^ 2 *
        (mechanismRisk
          (uniformRelease (fun _ : Dataset X m => θ) measurable_const (1 / δ)) P
          (fun z : ℝ => ENNReal.ofReal ((z - θ) ^ 2))).toReal =
      1 / 12 := by
  have hquery_zero :
      (∫⁻ S : Dataset X m, ENNReal.ofReal (((fun _ : Dataset X m => θ) S - θ) ^ 2) ∂P) = 0 := by
    simp
  have hquery :
      (∫⁻ S : Dataset X m, ENNReal.ofReal (((fun _ : Dataset X m => θ) S - θ) ^ 2) ∂P) ≠ ⊤ := by
    rw [hquery_zero]
    simp
  rw [uniformRelease_normalizedRisk_eq P (fun _ : Dataset X m => θ)
    measurable_const θ δ hδ hquery]
  rw [hquery_zero]
  norm_num [dpGamma]

/-- Along any positive additive-budget sequence, the constant-query uniform
release has normalized squared risk converging to `1/12`.  The equality is
pointwise in the sequence index, so no unjustified asymptotic interchange is
used. -/
theorem uniformRelease_constant_normalizedRisk_tendsto
    (P : Measure (Dataset X m)) [IsProbabilityMeasure P]
    (θ : ℝ) (δ : ℕ → ℝ) (hδ : ∀ k, 0 < δ k) :
    Tendsto
      (fun k => (dpGamma 0 (δ k)) ^ 2 *
        (mechanismRisk
          (uniformRelease (fun _ : Dataset X m => θ) measurable_const (1 / δ k)) P
          (fun z : ℝ => ENNReal.ofReal ((z - θ) ^ 2))).toReal)
      atTop (𝓝 (1 / 12 : ℝ)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [] with k
  exact (uniformRelease_constant_normalizedRisk_eq P θ (δ k) (hδ k)).symm

/- The uniform endpoint can be used along a general nonnegative budget
   sequence, even when the individual epsilon coordinates are positive.  The
   only asymptotic input is that the finite DP share tends to zero: the exact
   budget identity then forces δₙ/γₙ to tend to one. -/
theorem uniformRelease_constant_dpGamma_normalizedRisk_tendsto_of_zero_share
    (P : Measure (Dataset X m)) [IsProbabilityMeasure P]
    (θ : ℝ) (ε δ : ℕ → ℝ)
    (hε : ∀ n, 0 ≤ ε n) (hδpos : ∀ n, 0 < δ n)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 0)) :
    Tendsto
      (fun n => (dpGamma (ε n) (δ n)) ^ 2 *
        (mechanismRisk
          (uniformRelease (fun _ : Dataset X m => θ) measurable_const
            (1 / δ n)) P
          (fun z : ℝ => ENNReal.ofReal ((z - θ) ^ 2))).toReal)
      atTop (𝓝 (1 / 12 : ℝ)) := by
  have hγpos : ∀ n, 0 < dpGamma (ε n) (δ n) := by
    intro n
    unfold dpGamma
    have hexp : 1 ≤ Real.exp (ε n) := Real.one_le_exp (hε n)
    linarith [hδpos n]
  have hδratio : Tendsto
      (fun n => δ n / dpGamma (ε n) (δ n)) atTop (𝓝 1) := by
    have hsub : Tendsto
        (fun n => (1 : ℝ) - dpKappa (ε n) (δ n)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds.sub hshare)
    apply hsub.congr'
    filter_upwards [] with n
    have hrel := dpKappa_add_delta_ratio_of_ne_zero (hγpos n).ne'
    linarith
  have hγratio : Tendsto
      (fun n => dpGamma (ε n) (δ n) / δ n) atTop (𝓝 1) := by
    have hinv := hδratio.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
    have hinv' : Tendsto
        (fun n => (δ n / dpGamma (ε n) (δ n))⁻¹)
          atTop (𝓝 1) := by
      simpa using hinv
    apply hinv'.congr'
    filter_upwards [] with n
    field_simp [hδpos n |>.ne', (hγpos n).ne']
  have hratio_sq : Tendsto
      (fun n => (dpGamma (ε n) (δ n) / δ n) ^ 2)
      atTop (𝓝 1) := by
    simpa using hγratio.pow 2
  have hscaled : Tendsto
      (fun n => (dpGamma (ε n) (δ n) / δ n) ^ 2 * (1 / 12 : ℝ))
      atTop (𝓝 (1 / 12 : ℝ)) := by
    simpa using hratio_sq.mul (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => (1 / 12 : ℝ)) atTop (𝓝 (1 / 12 : ℝ)))
  apply hscaled.congr'
  filter_upwards [] with n
  have hbase := uniformRelease_constant_normalizedRisk_eq
    P θ (δ n) (hδpos n)
  have hbase' : (δ n) ^ 2 *
      (mechanismRisk
        (uniformRelease (fun _ : Dataset X m => θ) measurable_const
          (1 / δ n)) P
        (fun z : ℝ => ENNReal.ofReal ((z - θ) ^ 2))).toReal =
      1 / 12 := by
    simpa [dpGamma] using hbase
  calc
    (dpGamma (ε n) (δ n) / δ n) ^ 2 * (1 / 12 : ℝ) =
        (dpGamma (ε n) (δ n) / δ n) ^ 2 *
          ((δ n) ^ 2 *
            (mechanismRisk
              (uniformRelease (fun _ : Dataset X m => θ) measurable_const
                (1 / δ n)) P
              (fun z : ℝ => ENNReal.ofReal ((z - θ) ^ 2))).toReal) := by
      rw [hbase']
    _ = (dpGamma (ε n) (δ n)) ^ 2 *
        (mechanismRisk
          (uniformRelease (fun _ : Dataset X m => θ) measurable_const
            (1 / δ n)) P
          (fun z : ℝ => ENNReal.ofReal ((z - θ) ^ 2))).toReal := by
      field_simp [hδpos n |>.ne']

/-- If the query's sampling contribution is negligible after the DP scaling,
the same uniform release reaches the `κ = 0` endpoint `1/12`.  The
negligibility condition is stated on the existing extended-valued query risk,
after conversion to `ℝ`; this keeps finiteness and the asymptotic scope
explicit. -/
theorem uniformRelease_normalizedRisk_tendsto_of_query_term_tendsto_zero
    (P : Measure (Dataset X m)) [IsProbabilityMeasure P]
    (q : Dataset X m → ℝ) (hq : Measurable q) (θ : ℝ)
    (δ : ℕ → ℝ) (hδ : ∀ k, 0 < δ k)
    (hquery : (∫⁻ S, ENNReal.ofReal ((q S - θ) ^ 2) ∂P) ≠ ⊤)
    (hterm : Tendsto
      (fun k => (δ k) ^ 2 *
        (∫⁻ S, ENNReal.ofReal ((q S - θ) ^ 2) ∂P).toReal)
      atTop (𝓝 0)) :
    Tendsto
      (fun k => (dpGamma 0 (δ k)) ^ 2 *
        (mechanismRisk
          (uniformRelease q hq (1 / δ k)) P
          (fun z : ℝ => ENNReal.ofReal ((z - θ) ^ 2))).toReal)
      atTop (𝓝 (1 / 12 : ℝ)) := by
  have hsum := hterm.add (tendsto_const_nhds :
    Tendsto (fun _ : ℕ => (1 / 12 : ℝ)) atTop (𝓝 (1 / 12 : ℝ)))
  have hsum' : Tendsto
      (fun k => (δ k) ^ 2 *
        (∫⁻ S, ENNReal.ofReal ((q S - θ) ^ 2) ∂P).toReal + 1 / 12)
      atTop (𝓝 (1 / 12 : ℝ)) := by
    simpa using hsum
  apply Filter.Tendsto.congr' ?_ hsum'
  filter_upwards [] with k
  exact (uniformRelease_normalizedRisk_eq P q hq θ (δ k) (hδ k) hquery).symm

/- The preceding fixed-query result also has a genuinely moving-sequence
   version. Both the sample law and the query may vary with the index; the
   only asymptotic input is the displayed, normalized query contribution.
   This is deliberately a risk-transfer interface, rather than a claim that
   a particular statistical construction has that contribution tending to
   zero. -/
theorem uniformRelease_normalizedRisk_tendsto_of_query_sequence_term_tendsto_zero
    (P : ℕ → Measure (Dataset X m)) [∀ n, IsProbabilityMeasure (P n)]
    (q : ℕ → Dataset X m → ℝ) (hq : ∀ n, Measurable (q n))
    (θ δ : ℕ → ℝ) (hδ : ∀ n, 0 < δ n)
    (hquery : ∀ n,
      (∫⁻ S, ENNReal.ofReal ((q n S - θ n) ^ 2) ∂P n) ≠ ⊤)
    (hterm : Tendsto
      (fun n => (δ n) ^ 2 *
        (∫⁻ S, ENNReal.ofReal ((q n S - θ n) ^ 2) ∂P n).toReal)
      atTop (𝓝 0)) :
    Tendsto
      (fun n => (dpGamma 0 (δ n)) ^ 2 *
        (mechanismRisk
          (uniformRelease (q n) (hq n) (1 / δ n)) (P n)
          (fun z : ℝ => ENNReal.ofReal ((z - θ n) ^ 2))).toReal)
      atTop (𝓝 (1 / 12 : ℝ)) := by
  have hsum := hterm.add (tendsto_const_nhds :
    Tendsto (fun _ : ℕ => (1 / 12 : ℝ)) atTop (𝓝 (1 / 12 : ℝ)))
  have hsum' : Tendsto
      (fun n => (δ n) ^ 2 *
        (∫⁻ S, ENNReal.ofReal ((q n S - θ n) ^ 2) ∂P n).toReal + 1 / 12)
      atTop (𝓝 (1 / 12 : ℝ)) := by
    simpa using hsum
  apply Filter.Tendsto.congr' ?_ hsum'
  filter_upwards [] with n
  exact (uniformRelease_normalizedRisk_eq (P n) (q n) (hq n) (θ n)
    (δ n) (hδ n) (hquery n)).symm

/- The dependent-sample-size form is the endpoint counterpart needed when the
   asymptotic index is also the dataset length.  All query and finiteness
   hypotheses remain pointwise in that index. -/
theorem uniformRelease_dep_normalizedRisk_tendsto_of_query_sequence_term_tendsto_zero
    {X : Type*} [MeasurableSpace X]
    (P : ∀ n : ℕ, Measure (Dataset X n))
    [hP : ∀ n, IsProbabilityMeasure (P n)]
    (q : ∀ n : ℕ, Dataset X n → ℝ)
    (hq : ∀ n, Measurable (q n))
    (θ δ : ℕ → ℝ) (hδ : ∀ n, 0 < δ n)
    (hquery : ∀ n,
      (∫⁻ S, ENNReal.ofReal ((q n S - θ n) ^ 2) ∂P n) ≠ ⊤)
    (hterm : Tendsto
      (fun n => (δ n) ^ 2 *
        (∫⁻ S, ENNReal.ofReal ((q n S - θ n) ^ 2) ∂P n).toReal)
      atTop (𝓝 0)) :
    Tendsto
      (fun n => (dpGamma 0 (δ n)) ^ 2 *
        (mechanismRisk
          (uniformRelease (q n) (hq n) (1 / δ n)) (P n)
          (fun z : ℝ => ENNReal.ofReal ((z - θ n) ^ 2))).toReal)
      atTop (𝓝 (1 / 12 : ℝ)) := by
  have hsum := hterm.add (tendsto_const_nhds :
    Tendsto (fun _ : ℕ => (1 / 12 : ℝ)) atTop (𝓝 (1 / 12 : ℝ)))
  have hsum' : Tendsto
      (fun n => (δ n) ^ 2 *
        (∫⁻ S, ENNReal.ofReal ((q n S - θ n) ^ 2) ∂P n).toReal + 1 / 12)
      atTop (𝓝 (1 / 12 : ℝ)) := by
    simpa using hsum
  apply Filter.Tendsto.congr' ?_ hsum'
  filter_upwards [] with n
  exact (uniformRelease_normalizedRisk_eq (P n) (q n) (hq n) (θ n)
    (δ n) (hδ n) (hquery n)).symm

/- The zero-share endpoint remains valid when both budget coordinates vary.
   The release itself uses the additive coordinate `δ n`; the displayed
   `γ n` normalization is recovered from the explicit ratio `γ n / δ n → 1`.
   This keeps the budget conversion and the moving-query risk term separate. -/
theorem uniformRelease_dep_dpGamma_normalizedRisk_tendsto_of_zero_share_query_sequence
    {X : Type*} [MeasurableSpace X] {m : ℕ}
    (P : ∀ n : ℕ, Measure (Dataset X m))
    [hP : ∀ n, IsProbabilityMeasure (P n)]
    (q : ∀ n : ℕ, Dataset X m → ℝ)
    (hq : ∀ n, Measurable (q n))
    (θ ε δ : ℕ → ℝ)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 < δ n)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 0))
    (hquery : ∀ n,
      (∫⁻ S, ENNReal.ofReal ((q n S - θ n) ^ 2) ∂P n) ≠ ⊤)
    (hterm : Tendsto
      (fun n => (dpGamma (ε n) (δ n)) ^ 2 *
        (∫⁻ S, ENNReal.ofReal ((q n S - θ n) ^ 2) ∂P n).toReal)
      atTop (𝓝 0)) :
    Tendsto
      (fun n => (dpGamma (ε n) (δ n)) ^ 2 *
        (mechanismRisk
          (uniformRelease (q n) (hq n) (1 / δ n)) (P n)
          (fun z : ℝ => ENNReal.ofReal ((z - θ n) ^ 2))).toReal)
      atTop (𝓝 (1 / 12 : ℝ)) := by
  have hγpos : ∀ n, 0 < dpGamma (ε n) (δ n) := by
    intro n
    unfold dpGamma
    have hexp : 1 ≤ Real.exp (ε n) := Real.one_le_exp (hε n)
    linarith [hδ n]
  have hδratio : Tendsto
      (fun n => δ n / dpGamma (ε n) (δ n)) atTop (𝓝 1) := by
    have hsub : Tendsto
        (fun n => (1 : ℝ) - dpKappa (ε n) (δ n)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds.sub hshare)
    apply hsub.congr'
    filter_upwards [] with n
    have hrel := dpKappa_add_delta_ratio_of_ne_zero (hγpos n).ne'
    linarith
  have hγratio : Tendsto
      (fun n => dpGamma (ε n) (δ n) / δ n) atTop (𝓝 1) := by
    have hinv := hδratio.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
    have hinv' : Tendsto
        (fun n => (δ n / dpGamma (ε n) (δ n))⁻¹)
          atTop (𝓝 1) := by
      simpa using hinv
    apply hinv'.congr'
    filter_upwards [] with n
    field_simp [hδ n |>.ne', (hγpos n).ne']
  have hratio_sq : Tendsto
      (fun n => (dpGamma (ε n) (δ n) / δ n) ^ 2)
      atTop (𝓝 1) := by
    simpa using hγratio.pow 2
  have hnoise : Tendsto
      (fun n => (dpGamma (ε n) (δ n) / δ n) ^ 2 * (1 / 12 : ℝ))
      atTop (𝓝 (1 / 12 : ℝ)) := by
    simpa using hratio_sq.mul (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => (1 / 12 : ℝ)) atTop (𝓝 (1 / 12)))
  have hsum := hterm.add hnoise
  have hsum' : Tendsto
      (fun n => (dpGamma (ε n) (δ n)) ^ 2 *
          (∫⁻ S, ENNReal.ofReal ((q n S - θ n) ^ 2) ∂P n).toReal +
        (dpGamma (ε n) (δ n) / δ n) ^ 2 * (1 / 12 : ℝ))
      atTop (𝓝 (1 / 12 : ℝ)) := by
    simpa using hsum
  apply hsum'.congr'
  filter_upwards [] with n
  let R : ℝ :=
    (mechanismRisk
      (uniformRelease (q n) (hq n) (1 / δ n)) (P n)
      (fun z : ℝ => ENNReal.ofReal ((z - θ n) ^ 2))).toReal
  have hbase : (δ n) ^ 2 * R =
      (δ n) ^ 2 *
          (∫⁻ S, ENNReal.ofReal ((q n S - θ n) ^ 2) ∂P n).toReal +
        1 / 12 := by
    dsimp [R]
    have h := uniformRelease_normalizedRisk_eq
      (P n) (q n) (hq n) (θ n) (δ n) (hδ n) (hquery n)
    simpa [dpGamma] using h
  have hfactor : (dpGamma (ε n) (δ n)) ^ 2 * R =
      (dpGamma (ε n) (δ n) / δ n) ^ 2 * ((δ n) ^ 2 * R) := by
    field_simp [hδ n |>.ne']
  rw [hfactor, hbase]
  field_simp [hδ n |>.ne']

/- The `dpSigmaSq` scale contains both the sampling term `1/n` and the
privacy term `1/(n δ)^2`.  A release at the matching privacy scale
`1/(n δ)` therefore has an exact risk ratio which is a rational function of
`n δ^2`; this is the finite-sample interface needed before taking any
asymptotic regime. -/
theorem uniformRelease_constant_dpSigmaSq_normalizedRisk_eq
    (P : Measure (Dataset X m)) [IsProbabilityMeasure P]
    (θ : ℝ) {n : ℕ} (hn : 0 < n) (δ : ℝ) (hδ : 0 < δ) :
    (mechanismRisk
      (uniformRelease (fun _ : Dataset X m => θ) measurable_const
        (1 / ((n : ℝ) * δ))) P
      (fun z : ℝ => ENNReal.ofReal ((z - θ) ^ 2))).toReal /
        dpSigmaSq n 0 δ =
      1 / (12 * (1 + (n : ℝ) * δ ^ 2)) := by
  let R : ℝ :=
    (mechanismRisk
      (uniformRelease (fun _ : Dataset X m => θ) measurable_const
        (1 / ((n : ℝ) * δ))) P
      (fun z : ℝ => ENNReal.ofReal ((z - θ) ^ 2))).toReal
  have hrisk : R = (1 / ((n : ℝ) * δ)) ^ 2 / 12 := by
    dsimp [R]
    rw [mechanismRisk_uniformRelease_constant]
    rw [ENNReal.toReal_ofReal]
    positivity
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hδ' : δ ≠ 0 := ne_of_gt hδ
  have hγ : dpGamma 0 δ = δ := by
    simp [dpGamma]
  change R / dpSigmaSq n 0 δ = _
  rw [hrisk, dpSigmaSq, dpTau, hγ]
  field_simp [hn', hδ']
  ring

/- In the privacy-dominated regime `n δ_n^2 → 0`, the preceding exact ratio
converges to the uniform endpoint constant.  The hypothesis states the
regime explicitly; no universal limit over arbitrary privacy schedules is
claimed. -/
theorem uniformRelease_constant_dpSigmaSq_normalizedRisk_tendsto
    (P : Measure (Dataset X m)) [IsProbabilityMeasure P]
    (θ : ℝ) (δ : ℕ → ℝ) (hδ : ∀ k, 0 < δ k)
    (hlim : Tendsto (fun k : ℕ => (k : ℝ) * (δ k) ^ 2) atTop (𝓝 0)) :
    Tendsto
      (fun k : ℕ =>
        (mechanismRisk
          (uniformRelease (fun _ : Dataset X m => θ) measurable_const
            (1 / ((k : ℝ) * δ (k : ℕ)))) P
          (fun z : ℝ => ENNReal.ofReal ((z - θ) ^ 2))).toReal /
          dpSigmaSq (k : ℕ) 0 (δ (k : ℕ)))
      atTop (𝓝 (1 / 12 : ℝ)) := by
  have hcont : ContinuousAt (fun x : ℝ => 1 / (12 * (1 + x))) 0 := by
    exact continuousAt_const.div₀
      (continuousAt_const.mul (continuousAt_const.add continuousAt_id)) (by norm_num)
  have hformula : Tendsto
      (fun k : ℕ => 1 / (12 * (1 + (k : ℝ) * (δ (k : ℕ)) ^ 2)))
      atTop (𝓝 (1 / 12 : ℝ)) := by
    have h := hcont.tendsto.comp hlim
    convert h using 1
    · funext k
      rfl
    · norm_num
  apply hformula.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  exact (uniformRelease_constant_dpSigmaSq_normalizedRisk_eq
    P θ hk (δ (k : ℕ)) (hδ (k : ℕ))).symm


/-! ### A concrete private minimax upper interface -/

/-- The vector-valued risk of a scalar uniform release, after the canonical
embedding, is exactly its scalar squared-error risk. -/
theorem mechanismWorstCaseRisk_uniformRelease_scalarE1_eq
    {X : Type*} [MeasurableSpace X] {n : ℕ}
    (P : ℝ → Measure X) (q : Dataset X n → ℝ) (hq : Measurable q)
    (b : ℝ) (T : Set ℝ) :
    mechanismWorstCaseRisk P scalarE1 (uniformRelease q hq b) scalarE1
      (ContinuousLinearMap.id ℝ (E 1)) T =
      ⨆ θ : T, mechanismRisk (uniformRelease q hq b) (iidLaw (P θ.val) n)
        (fun z : ℝ => ENNReal.ofReal ((z - θ.val) ^ 2)) := by
  unfold mechanismWorstCaseRisk
  apply iSup_congr
  intro θ
  congr 1
  funext z
  exact quadraticLoss_scalarE1 θ.val z

/-- A constant uniform release gives an explicit finite-sample upper bound for
approximate-DP Euclidean minimax risk on any bounded scalar parameter window.
The probability-law assumption is explicit because the exact additive risk
identity uses the iid product probability instance. -/
theorem uniformRelease_constant_approxDP_minimax_le
    {X : Type*} [MeasurableSpace X]
    (P : ℝ → Measure X) [∀ θ, IsProbabilityMeasure (P θ)]
    (n : ℕ) (ε δ c R : ℝ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hδpos : 0 < δ) (T : Set ℝ)
    (hT : ∀ θ ∈ T, |θ - c| ≤ R) :
    approxDPMinimaxRisk P scalarE1 n ε δ
        (ContinuousLinearMap.id ℝ (E 1)) T ≤
      ENNReal.ofReal (R ^ 2 + (1 / δ) ^ 2 / 12) := by
  let M := uniformRelease (fun _ : Dataset X n => c) measurable_const (1 / δ)
  have hM : IsApproxDP M ε δ := by
    rw [show M = uniformRelease (fun _ : Dataset X n => c)
      measurable_const (1 / δ) by rfl]
    exact isApproxDP_mono M
      (isApproxDP_uniformRelease_constant c δ hδpos) hε le_rfl
  apply (approxDPMinimaxRisk_le_mechanism P scalarE1 M hM
    scalarE1 scalarE1_measurable (ContinuousLinearMap.id ℝ (E 1)) T).trans
  rw [show M = uniformRelease (fun _ : Dataset X n => c)
    measurable_const (1 / δ) by rfl]
  rw [mechanismWorstCaseRisk_uniformRelease_scalarE1_eq]
  apply iSup_le
  intro θ
  rw [mechanismRisk_uniformRelease_additive]
  have hconst :
      (∫⁻ S : Dataset X n,
        ENNReal.ofReal (((fun _ : Dataset X n => c) S - θ.val) ^ 2)
          ∂iidLaw (P θ.val) n) = ENNReal.ofReal ((c - θ.val) ^ 2) := by
    simp
  rw [hconst]
  rw [← ENNReal.ofReal_add (sq_nonneg (c - θ.val))
    (by positivity : 0 ≤ (1 / δ) ^ 2 / 12)]
  apply ENNReal.ofReal_le_ofReal
  have hθ := hT θ.val θ.property
  have hR : 0 ≤ R := (abs_nonneg (θ.val - c)).trans hθ
  have hsquares : |θ.val - c| ^ 2 ≤ R ^ 2 :=
    (sq_le_sq₀ (abs_nonneg (θ.val - c)) hR).mpr hθ
  have heq : (c - θ.val) ^ 2 = |θ.val - c| ^ 2 := by
    calc
      (c - θ.val) ^ 2 = (θ.val - c) ^ 2 := by ring
      _ = |θ.val - c| ^ 2 := by rw [sq_abs]
  rw [heq]
  exact add_le_add_left hsquares _


/-- A moving-query uniform endpoint release gives the normalized minimax upper
bound at `κ = 0`.  Unit sensitivity, pointwise query finiteness, and the
vanishing `δₙ²` query term remain explicit; the universal noise constant is
`1/12`. -/
theorem uniformRelease_approxDP_minimax_limsup_le_of_query_sequence_term
    {X : Type*} [MeasurableSpace X]
    (P : ℝ → Measure X) [∀ θ, IsProbabilityMeasure (P θ)]
    (q : ∀ n : ℕ, Dataset X n → ℝ) (hq : ∀ n, Measurable (q n))
    (θ δ : ℕ → ℝ) (hδ : ∀ n, 0 < δ n)
    (hSens : ∀ n, ∀ S T : Dataset X n, Adjacent S T →
      |q n S - q n T| ≤ 1)
    (hquery : ∀ n,
      (∫⁻ S, ENNReal.ofReal ((q n S - θ n) ^ 2) ∂iidLaw (P (θ n)) n) ≠ ⊤)
    (hquery_term : Tendsto
      (fun n => (δ n) ^ 2 *
        (∫⁻ S, ENNReal.ofReal ((q n S - θ n) ^ 2) ∂iidLaw (P (θ n)) n).toReal)
      atTop (𝓝 0)) :
    limsup (fun n => ENNReal.ofReal ((δ n) ^ 2) *
      approxDPMinimaxRisk P scalarE1 n 0 (δ n)
        (ContinuousLinearMap.id ℝ (E 1)) ({θ n} : Set ℝ)) atTop ≤
      ENNReal.ofReal (1 / 12 : ℝ) := by
  let M : ∀ n : ℕ, Mechanism X ℝ n := fun n =>
    uniformRelease (q n) (hq n) ((δ n)⁻¹)
  have hM : ∀ n, IsApproxDP (M n) 0 (δ n) := by
    intro n
    dsimp [M]
    exact isApproxDP_uniformRelease_unitSensitivity_scaled
      (q n) (hq n) (hδ n) (hSens n)
  have hupper := approxDP_mechanismSequence_risk_limsup_upperBound
    P scalarE1 (fun _ => 0) δ
      (ContinuousLinearMap.id ℝ (E 1))
      (fun n => ({θ n} : Set ℝ))
      (fun n => (δ n) ^ 2) M hM
      (fun _ : ℕ => fun z : ℝ => scalarE1 z)
      (fun _ => scalarE1_measurable)
  apply hupper.trans
  have hM_eq (n : ℕ) : M n = uniformRelease (q n) (hq n) ((δ n)⁻¹) := by rfl
  have hRiskFinite (n : ℕ) :
      (mechanismRisk (M n) (iidLaw (P (θ n)) n)
        (fun z : ℝ => ENNReal.ofReal ((z - θ n) ^ 2))) ≠ ⊤ := by
    rw [hM_eq, mechanismRisk_uniformRelease_additive]
    exact (ENNReal.add_ne_top).2 ⟨hquery n, by simp⟩
  have hWorstEq (n : ℕ) :
      mechanismWorstCaseRisk P scalarE1 (M n)
        (fun z : ℝ => scalarE1 z)
        (ContinuousLinearMap.id ℝ (E 1)) ({θ n} : Set ℝ) =
      mechanismRisk (M n) (iidLaw (P (θ n)) n)
        (fun z : ℝ => ENNReal.ofReal ((z - θ n) ^ 2)) := by
    unfold mechanismWorstCaseRisk
    apply le_antisymm
    · apply iSup_le
      intro u
      have hu : u.val = θ n := Set.mem_singleton_iff.mp u.property
      rw [hu]
      rw [show (fun z : ℝ => quadraticLoss (ContinuousLinearMap.id ℝ (E 1))
          (scalarE1 (θ n)) ((fun z : ℝ => scalarE1 z) z)) =
          (fun z : ℝ => ENNReal.ofReal ((z - θ n) ^ 2)) by
            funext z
            simpa using quadraticLoss_scalarE1 (θ n) z]
    · have hle := le_iSup (fun u : ({θ n} : Set ℝ) =>
        mechanismRisk (M n) (iidLaw (P u.val) n)
          (fun z => quadraticLoss (ContinuousLinearMap.id ℝ (E 1))
            (scalarE1 u.val) (scalarE1 z))) ⟨θ n, by simp⟩
      simpa [quadraticLoss_scalarE1] using hle
  have hrisk0 := uniformRelease_dep_normalizedRisk_tendsto_of_query_sequence_term_tendsto_zero
    (fun n => iidLaw (P (θ n)) n) q hq θ δ hδ hquery hquery_term
  have hrisk : Tendsto
      (fun n => (δ n) ^ 2 *
        (mechanismRisk (uniformRelease (q n) (hq n) ((δ n)⁻¹))
          (iidLaw (P (θ n)) n)
          (fun z : ℝ => ENNReal.ofReal ((z - θ n) ^ 2))).toReal)
      atTop (𝓝 (1 / 12 : ℝ)) := by
    simpa [dpGamma] using hrisk0
  have hright :
      limsup (fun n => ENNReal.ofReal ((δ n) ^ 2) *
        mechanismWorstCaseRisk P scalarE1 (M n)
          (fun z : ℝ => scalarE1 z)
          (ContinuousLinearMap.id ℝ (E 1)) ({θ n} : Set ℝ)) atTop =
      ENNReal.ofReal (1 / 12 : ℝ) := by
    have hright_eq :
        (fun n => ENNReal.ofReal ((δ n) ^ 2) *
          mechanismWorstCaseRisk P scalarE1 (M n)
            (fun z : ℝ => scalarE1 z)
            (ContinuousLinearMap.id ℝ (E 1)) ({θ n} : Set ℝ)) =
        (fun n => ENNReal.ofReal ((δ n) ^ 2) *
          ENNReal.ofReal ((mechanismRisk (M n) (iidLaw (P (θ n)) n)
            (fun z : ℝ => ENNReal.ofReal ((z - θ n) ^ 2))).toReal)) := by
      funext n
      rw [hWorstEq n, ENNReal.ofReal_toReal (hRiskFinite n)]
    rw [hright_eq]
    exact limsup_ofReal_mul_ofReal_eq_of_tendsto
      (fun n => (δ n) ^ 2)
      (fun n => (mechanismRisk (M n) (iidLaw (P (θ n)) n)
        (fun z : ℝ => ENNReal.ofReal ((z - θ n) ^ 2))).toReal)
      (1 / 12 : ℝ)
      (fun n => sq_nonneg _)
      (by simpa [hM_eq] using hrisk)
  exact le_of_eq hright

end FormalDP
