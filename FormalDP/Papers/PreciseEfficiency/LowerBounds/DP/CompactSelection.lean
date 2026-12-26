import FormalDP.Papers.PreciseEfficiency.Setup.DPFiniteProfileLimit
import FormalDP.PrivateStatistics.CompactProfileSelection
import FormalDP.Probability.OnePointLaws

/-!
# Actual compact-output profile selection for moving DP laws

This module packages the event recursion for the actual iid output laws.  The
only model-specific input is the scaled one-record total-variation limit;
compact output then supplies one common subsequence and the limiting profile
laws, with no preassigned output-law limits.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace FormalDP

variable {I X Z : Type*}

/-- The actual output law obtained from the `n`-sample mechanism and the
`n`-sample iid input law at index `i`. -/
noncomputable def actualIidOutputLaw
    [MeasurableSpace X] [MeasurableSpace Z]
    (P : I → ℕ → ProbabilityMeasure X)
    (M : ∀ n : ℕ, Mechanism X Z n) (i : I) (n : ℕ) : ProbabilityMeasure Z :=
  ⟨(M n).kernel ∘ₘ iidLaw (P i n : Measure X) n, by infer_instance⟩

/-- Actual iid profile selection inside any prescribed strictly increasing
subsequence. Sample sizes and laws retain their original indices. -/
theorem exists_common_actual_iid_output_profile_subseq_along
    [Countable I] [PseudoMetricSpace I]
    [MeasurableSpace X]
    [PseudoMetricSpace Z] [T2Space Z] [MeasurableSpace Z] [BorelSpace Z]
    [SecondCountableTopology Z] [CompactSpace Z]
    (v : ℕ → ℕ) (hv : StrictMono v)
    (κ₀ : ℝ)
    (P : I → ℕ → ProbabilityMeasure X)
    (M : ∀ n : ℕ, Mechanism X Z n)
    (ε δ : ℕ → ℝ)
    (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (hε : ∀ n, 0 ≤ ε n)
    (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hκ : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ₀))
    (hTV : ∀ i j, Tendsto
      (fun n => dpTau n (ε n) (δ n) *
        (probabilityTV (P i n : Measure X) (P j n : Measure X)).toReal)
      atTop (𝓝 (dist i j))) :
    ∃ u : ℕ → ℕ, StrictMono u ∧
      ∃ law : I → ProbabilityMeasure Z,
        (∀ i, Tendsto ((actualIidOutputLaw P M i) ∘ (v ∘ u))
          atTop (𝓝 (law i))) ∧
        (∀ i j A, MeasurableSet A →
          (law i : Measure Z) A ≤
            profileFactor κ₀ (dist i j) * (law j : Measure Z) A +
              profileDefect κ₀ (dist i j)) := by
  let μ : I → ℕ → ProbabilityMeasure Z := fun i n =>
    actualIidOutputLaw P M i n
  let c : I → I → ℕ → ℝ≥0∞ := fun i j n =>
    recordContractionFactor (ε n)
      (probabilityTV (P i n : Measure X) (P j n : Measure X)).toReal ^ n
  let b : I → I → ℕ → ℝ≥0∞ := fun i j n =>
    recordContractionDefect (ε n) (δ n)
      (probabilityTV (P i n : Measure X) (P j n : Measure X)).toReal n
  have hc : ∀ i j, Tendsto (c i j) atTop
      (𝓝 (profileFactor κ₀ (dist i j))) := by
    intro i j
    have hp : ∀ n, 0 ≤
        (probabilityTV (P i n : Measure X) (P j n : Measure X)).toReal := by
      intro n
      exact ENNReal.toReal_nonneg
    have hpair := dpRecordContraction_factor_defect_tendsto
      (ε := ε) (δ := δ)
      (p := fun n =>
        (probabilityTV (P i n : Measure X) (P j n : Measure X)).toReal)
      (κ₀ := κ₀) (d₀ := dist i j) hε hδ hp hτ hκ (hTV i j)
    have hfst := (continuous_fst.tendsto
      (profileFactor κ₀ (dist i j), profileDefect κ₀ (dist i j))).comp hpair
    simpa [c, Function.comp_def] using hfst
  have hb : ∀ i j, Tendsto (b i j) atTop
      (𝓝 (profileDefect κ₀ (dist i j))) := by
    intro i j
    have hp : ∀ n, 0 ≤
        (probabilityTV (P i n : Measure X) (P j n : Measure X)).toReal := by
      intro n
      exact ENNReal.toReal_nonneg
    have hpair := dpRecordContraction_factor_defect_tendsto
      (ε := ε) (δ := δ)
      (p := fun n =>
        (probabilityTV (P i n : Measure X) (P j n : Measure X)).toReal)
      (κ₀ := κ₀) (d₀ := dist i j) hε hδ hp hτ hκ (hTV i j)
    have hsnd := (continuous_snd.tendsto
      (profileFactor κ₀ (dist i j), profileDefect κ₀ (dist i j))).comp hpair
    simpa [b, Function.comp_def] using hsnd
  have hineq : ∀ i j, ∀ᶠ n in atTop,
      ∀ A : Set Z, MeasurableSet A →
        (μ i n : Measure Z) A ≤ c i j n * (μ j n : Measure Z) A + b i j n := by
    intro i j
    filter_upwards [] with n
    intro A hA
    have hbase := mixedIID_record_event_le
      (P i n : Measure X) (P j n : Measure X) (M n)
      (hM n) (hε n) (hδ n) A hA
    change ((M n).kernel ∘ₘ iidLaw (P i n : Measure X) n) A ≤
      recordContractionFactor (ε n)
          (probabilityTV (P i n : Measure X) (P j n : Measure X)).toReal ^ n *
        ((M n).kernel ∘ₘ iidLaw (P j n : Measure X) n) A +
      recordContractionDefect (ε n) (δ n)
        (probabilityTV (P i n : Measure X) (P j n : Measure X)).toReal n
    simpa [mixedIIDLaw, iidLaw] using hbase
  obtain ⟨u, hu, law, hweak, hprofile⟩ :=
    exists_common_profile_subseq_of_eventually_affine κ₀
      (fun i => μ i ∘ v) (fun i j => c i j ∘ v) (fun i j => b i j ∘ v)
      (fun i j => (hc i j).comp hv.tendsto_atTop)
      (fun i j => (hb i j).comp hv.tendsto_atTop)
      (fun i j => hv.tendsto_atTop.eventually (hineq i j))
  refine ⟨u, hu, law, ?_, hprofile⟩
  intro i
  simpa [μ, actualIidOutputLaw, Function.comp_def] using! hweak i


theorem exists_common_actual_iid_output_profile_subseq_onePoint_along
    {d : ℕ} [Countable I] [PseudoMetricSpace I]
    [MeasurableSpace X]
    (v : ℕ → ℕ) (hv : StrictMono v)
    (κ₀ : ℝ)
    (P : I → ℕ → ProbabilityMeasure X)
    (M : ∀ n : ℕ, Mechanism X (Fin d → ℝ) n)
    (ε δ : ℕ → ℝ)
    (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (hε : ∀ n, 0 ≤ ε n)
    (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hκ : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ₀))
    (hTV : ∀ i j, Tendsto
      (fun n => dpTau n (ε n) (δ n) *
        (probabilityTV (P i n : Measure X) (P j n : Measure X)).toReal)
      atTop (𝓝 (dist i j))) :
    ∃ u : ℕ → ℕ, StrictMono u ∧
      ∃ law : I → ProbabilityMeasure (OnePoint (Fin d → ℝ)),
        (∀ i, Tendsto
          ((fun n => onePointMap (actualIidOutputLaw P M i n)) ∘ (v ∘ u))
          atTop (𝓝 (law i))) ∧
        (∀ i j A, MeasurableSet A →
        (law i : Measure (OnePoint (Fin d → ℝ))) A ≤
            profileFactor κ₀ (dist i j) * (law j : Measure (OnePoint (Fin d → ℝ))) A +
              profileDefect κ₀ (dist i j)) := by
  let m : MetricSpace (OnePoint (Fin d → ℝ)) :=
    TopologicalSpace.metrizableSpaceMetric (OnePoint (Fin d → ℝ))
  let htop : (inferInstance : TopologicalSpace (OnePoint (Fin d → ℝ))) =
      @UniformSpace.toTopologicalSpace (OnePoint (Fin d → ℝ))
        (@PseudoMetricSpace.toUniformSpace (OnePoint (Fin d → ℝ)) m.toPseudoMetricSpace) := by
    rfl
  letI : MetricSpace (OnePoint (Fin d → ℝ)) := m.replaceTopology htop
  let Mc : ∀ n, Mechanism X (OnePoint (Fin d → ℝ)) n := fun n =>
    (M n).postprocess (fun z : Fin d → ℝ => (z : OnePoint (Fin d → ℝ)))
      OnePoint.continuous_coe.measurable
  have hMc : ∀ n, IsApproxDP (Mc n) (ε n) (δ n) := by
    intro n
    exact IsApproxDP.postprocess (M n) (hM n)
      (fun z : Fin d → ℝ => (z : OnePoint (Fin d → ℝ)))
      OnePoint.continuous_coe.measurable
  obtain ⟨u, hu, law, hweak, hprofile⟩ :=
    exists_common_actual_iid_output_profile_subseq_along v hv κ₀ P Mc ε δ hMc hε hδ hτ hκ hTV
  have heq : ∀ i n,
      actualIidOutputLaw P Mc i n = onePointMap (actualIidOutputLaw P M i n) := by
    intro i n
    apply Subtype.ext
    change iidOutputLaw ((M n).postprocess
        (fun z : Fin d → ℝ => (z : OnePoint (Fin d → ℝ)))
        OnePoint.continuous_coe.measurable) (P i n : Measure X) =
      (iidOutputLaw (M n) (P i n : Measure X)).map
        (fun z : Fin d → ℝ => (z : OnePoint (Fin d → ℝ)))
    unfold iidOutputLaw Mechanism.postprocess
    rw [← Measure.map_comp _ _ OnePoint.continuous_coe.measurable]
  refine ⟨u, hu, law, ?_, hprofile⟩
  intro i
  apply (hweak i).congr'
  filter_upwards [] with n
  exact heq i (v (u n))

/-- Unrestricted selection is the identity-subsequence specialization. -/
theorem exists_common_actual_iid_output_profile_subseq
    [Countable I] [PseudoMetricSpace I]
    [MeasurableSpace X]
    [PseudoMetricSpace Z] [T2Space Z] [MeasurableSpace Z] [BorelSpace Z]
    [SecondCountableTopology Z] [CompactSpace Z]
    (κ₀ : ℝ)
    (P : I → ℕ → ProbabilityMeasure X)
    (M : ∀ n : ℕ, Mechanism X Z n)
    (ε δ : ℕ → ℝ)
    (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (hε : ∀ n, 0 ≤ ε n)
    (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hκ : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ₀))
    (hTV : ∀ i j, Tendsto
      (fun n => dpTau n (ε n) (δ n) *
        (probabilityTV (P i n : Measure X) (P j n : Measure X)).toReal)
      atTop (𝓝 (dist i j))) :
    ∃ u : ℕ → ℕ, StrictMono u ∧
      ∃ law : I → ProbabilityMeasure Z,
        (∀ i, Tendsto ((actualIidOutputLaw P M i) ∘ u)
          atTop (𝓝 (law i))) ∧
        (∀ i j A, MeasurableSet A →
          (law i : Measure Z) A ≤
            profileFactor κ₀ (dist i j) * (law j : Measure Z) A +
              profileDefect κ₀ (dist i j)) := by
  simpa [Function.comp_def] using
    exists_common_actual_iid_output_profile_subseq_along id strictMono_id
      κ₀ P M ε δ hM hε hδ hτ hκ hTV

/-- Compactified output with unrestricted subsequence selection. -/
theorem exists_common_actual_iid_output_profile_subseq_onePoint
    {d : ℕ} [Countable I] [PseudoMetricSpace I]
    [MeasurableSpace X]
    (κ₀ : ℝ)
    (P : I → ℕ → ProbabilityMeasure X)
    (M : ∀ n : ℕ, Mechanism X (Fin d → ℝ) n)
    (ε δ : ℕ → ℝ)
    (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (hε : ∀ n, 0 ≤ ε n)
    (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hκ : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ₀))
    (hTV : ∀ i j, Tendsto
      (fun n => dpTau n (ε n) (δ n) *
        (probabilityTV (P i n : Measure X) (P j n : Measure X)).toReal)
      atTop (𝓝 (dist i j))) :
    ∃ u : ℕ → ℕ, StrictMono u ∧
      ∃ law : I → ProbabilityMeasure (OnePoint (Fin d → ℝ)),
        (∀ i, Tendsto
          ((fun n => onePointMap (actualIidOutputLaw P M i n)) ∘ u)
          atTop (𝓝 (law i))) ∧
        (∀ i j A, MeasurableSet A →
        (law i : Measure (OnePoint (Fin d → ℝ))) A ≤
            profileFactor κ₀ (dist i j) * (law j : Measure (OnePoint (Fin d → ℝ))) A +
              profileDefect κ₀ (dist i j)) := by
  simpa [Function.comp_def] using
    exists_common_actual_iid_output_profile_subseq_onePoint_along id strictMono_id
      κ₀ P M ε δ hM hε hδ hτ hκ hTV

end FormalDP

namespace FormalDP
set_option maxHeartbeats 800000 in
/-! The actual mixed-product output TV obeys the capped profile modulus in
limsup, directly from the finite record contraction and the original budget
coordinates.  No output-law limit is used. -/
theorem probabilityTV_mixedIID_record_contraction_limsup_le_profileOmega
    {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (P Q : ℕ → Measure X) (M : ∀ n : ℕ, Mechanism X Z n)
    [hPprob : ∀ n, IsProbabilityMeasure (P n)]
    [hQprob : ∀ n, IsProbabilityMeasure (Q n)]
    {ε δ : ℕ → ℝ} {κ₀ d₀ : ℝ}
    (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hκ : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ₀))
    (hκ₀ : 0 ≤ κ₀) (hκ₀1 : κ₀ ≤ 1)
    (hdlim : Tendsto
      (fun n => dpTau n (ε n) (δ n) *
        (probabilityTV (P n) (Q n)).toReal) atTop (𝓝 d₀)) :
    limsup (fun n => probabilityTV
      ((M n).kernel ∘ₘ mixedIIDLaw (P n) (Q n) n n)
      ((M n).kernel ∘ₘ mixedIIDLaw (P n) (Q n) 0 n)) atTop ≤
      ENNReal.ofReal (dpProfileOmega κ₀ d₀) := by
  have hp : ∀ n, 0 ≤ (probabilityTV (P n) (Q n)).toReal := by
    intro n
    exact ENNReal.toReal_nonneg
  have hd₀ : 0 ≤ d₀ := by
    apply ge_of_tendsto hdlim
    exact Eventually.of_forall (fun n =>
      mul_nonneg (dpTau_nonneg n (hε n) (hδ n)) (hp n))
  have hpair := dpRecordContraction_factor_defect_tendsto
    (ε := ε) (δ := δ)
    (p := fun n => (probabilityTV (P n) (Q n)).toReal)
    (κ₀ := κ₀) (d₀ := d₀) hε hδ hp hτ hκ hdlim
  have hc : Tendsto
      (fun n => recordContractionFactor (ε n)
        (probabilityTV (P n) (Q n)).toReal ^ n) atTop
      (𝓝 (profileFactor κ₀ d₀)) := by
    exact (continuous_fst.tendsto
      (profileFactor κ₀ d₀, profileDefect κ₀ d₀)).comp hpair
  have hb : Tendsto
      (fun n => recordContractionDefect (ε n) (δ n)
        (probabilityTV (P n) (Q n)).toReal n) atTop
      (𝓝 (profileDefect κ₀ d₀)) := by
    exact (continuous_snd.tendsto
      (profileFactor κ₀ d₀, profileDefect κ₀ d₀)).comp hpair
  have hct : Tendsto
      (fun n => (recordContractionFactor (ε n)
        (probabilityTV (P n) (Q n)).toReal ^ n).toReal) atTop
      (𝓝 (profileFactor κ₀ d₀).toReal) := by
    exact (ENNReal.tendsto_toReal
      (by simp [profileFactor])).comp hc
  have hbt : Tendsto
      (fun n => (recordContractionDefect (ε n) (δ n)
        (probabilityTV (P n) (Q n)).toReal n).toReal) atTop
      (𝓝 (profileDefect κ₀ d₀).toReal) := by
    exact (ENNReal.tendsto_toReal
      (by simp [profileDefect])).comp hb
  have hreal : Tendsto
      (fun n =>
        (recordContractionFactor (ε n)
          (probabilityTV (P n) (Q n)).toReal ^ n).toReal - 1 +
        (recordContractionDefect (ε n) (δ n)
          (probabilityTV (P n) (Q n)).toReal n).toReal) atTop
      (𝓝 (dpProfilePhi κ₀ d₀)) := by
    have hsum := (hct.sub_const (1 : ℝ)).add hbt
    have hF : 0 ≤ Real.exp (κ₀ * d₀) := Real.exp_nonneg _
    have hD : 0 ≤ dpProfileDelta κ₀ d₀ :=
      dpProfileDelta_nonneg hκ₀ hκ₀1 hd₀
    convert hsum using 1
    simp only [profileFactor, profileDefect,
      ENNReal.toReal_ofReal hF, ENNReal.toReal_ofReal hD]
    simpa using congrArg (fun x : ℝ => 𝓝 x)
      (dpProfile_factor_sub_one_add_delta hκ₀ hκ₀1 hd₀).symm
  let out : ℕ → ENNReal := fun n => probabilityTV
      ((M n).kernel ∘ₘ mixedIIDLaw (P n) (Q n) n n)
      ((M n).kernel ∘ₘ mixedIIDLaw (P n) (Q n) 0 n)
  let bound : ℕ → ENNReal := fun n => ENNReal.ofReal
      ((recordContractionFactor (ε n)
          (probabilityTV (P n) (Q n)).toReal ^ n).toReal - 1 +
        (recordContractionDefect (ε n) (δ n)
          (probabilityTV (P n) (Q n)).toReal n).toReal)
  have hout : ∀ n, out n ≤ bound n := by
    intro n
    simpa [out, bound] using probabilityTV_mixedIID_record_contraction
      (P n) (Q n) (M n) (hM n) (hε n) (hδ n)
  have hbound : Tendsto bound atTop
      (𝓝 (ENNReal.ofReal (dpProfilePhi κ₀ d₀))) := by
    exact ENNReal.tendsto_ofReal hreal
  have hout_phi : limsup out atTop ≤
      ENNReal.ofReal (dpProfilePhi κ₀ d₀) := by
    calc
      limsup out atTop ≤ limsup bound atTop := by
        exact Filter.limsup_le_limsup (Eventually.of_forall hout)
      _ = ENNReal.ofReal (dpProfilePhi κ₀ d₀) := hbound.limsup_eq
  have hout_one : limsup out atTop ≤ 1 := by
    apply limsup_le_of_le
      (isCoboundedUnder_le_of_le atTop (x := 0)
        (fun n => bot_le))
    exact Eventually.of_forall (fun n => probabilityTV_le_one _ _)
  have hcap : limsup out atTop ≤ min 1
      (ENNReal.ofReal (dpProfilePhi κ₀ d₀)) :=
    le_min hout_one hout_phi
  calc
    limsup out atTop ≤ min 1 (ENNReal.ofReal (dpProfilePhi κ₀ d₀)) := hcap
    _ = ENNReal.ofReal (dpProfileOmega κ₀ d₀) := by
      rw [dpProfileOmega]
      calc
        min 1 (ENNReal.ofReal (dpProfilePhi κ₀ d₀)) =
            min (ENNReal.ofReal (1 : ℝ)) (ENNReal.ofReal (dpProfilePhi κ₀ d₀)) := by
          simp
        _ = ENNReal.ofReal (min 1 (dpProfilePhi κ₀ d₀)) :=
          (ENNReal.ofReal_min 1 (dpProfilePhi κ₀ d₀)).symm

end FormalDP

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology OnePoint
namespace FormalDP

/-- Specialize the mixed-product TV profile bound to two sequences of actual
one-record probability laws.  The endpoint mixed laws reduce to the ordinary
iid laws, so no output-law limit is supplied. -/
theorem probabilityTV_iid_output_limsup_le_profileOmega
    {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (P Q : ℕ → ProbabilityMeasure X)
    (M : ∀ n : ℕ, Mechanism X Z n)
    {ε δ : ℕ → ℝ} {κ₀ d₀ : ℝ}
    (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hκ : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ₀))
    (hκ₀ : 0 ≤ κ₀) (hκ₀1 : κ₀ ≤ 1)
    (hdlim : Tendsto
      (fun n => dpTau n (ε n) (δ n) *
        (probabilityTV (P n : Measure X) (Q n : Measure X)).toReal)
      atTop (𝓝 d₀)) :
    limsup (fun n => probabilityTV
      ((M n).kernel ∘ₘ iidLaw (P n : Measure X) n)
      ((M n).kernel ∘ₘ iidLaw (Q n : Measure X) n)) atTop ≤
      ENNReal.ofReal (dpProfileOmega κ₀ d₀) := by
  have h := probabilityTV_mixedIID_record_contraction_limsup_le_profileOmega
    (P := fun n => (P n : Measure X)) (Q := fun n => (Q n : Measure X)) M
    hM hε hδ hτ hκ hκ₀ hκ₀1 hdlim
  simpa [mixedIIDLaw, iidLaw] using h

/-- The same iid TV bound along any prescribed strictly increasing sample-size
subsequence. -/
theorem probabilityTV_iid_output_limsup_le_profileOmega_along
    {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (v : ℕ → ℕ) (hv : StrictMono v)
    (P Q : ℕ → ProbabilityMeasure X)
    (M : ∀ n : ℕ, Mechanism X Z n)
    {ε δ : ℕ → ℝ} {κ₀ d₀ : ℝ}
    (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hκ : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ₀))
    (hκ₀ : 0 ≤ κ₀) (hκ₀1 : κ₀ ≤ 1)
    (hdlim : Tendsto
      (fun n => dpTau n (ε n) (δ n) *
        (probabilityTV (P n : Measure X) (Q n : Measure X)).toReal)
      atTop (𝓝 d₀)) :
    limsup (fun n => probabilityTV
      ((M (v n)).kernel ∘ₘ iidLaw (P (v n) : Measure X) (v n))
      ((M (v n)).kernel ∘ₘ iidLaw (Q (v n) : Measure X) (v n))) atTop ≤
      ENNReal.ofReal (dpProfileOmega κ₀ d₀) := by
  let out : ℕ → ENNReal := fun n => probabilityTV
      ((M n).kernel ∘ₘ iidLaw (P n : Measure X) n)
      ((M n).kernel ∘ₘ iidLaw (Q n : Measure X) n)
  have hbase := probabilityTV_iid_output_limsup_le_profileOmega
    P Q M hM hε hδ hτ hκ hκ₀ hκ₀1 hdlim
  have hsub : Tendsto v atTop atTop := hv.tendsto_atTop
  have hcomp : limsup (fun n => out (v n)) atTop ≤ limsup out atTop := by
    simpa only [Function.comp_def] using hsub.limsup_comp_le_limsup (u := out)
  have hout : limsup out atTop ≤ ENNReal.ofReal (dpProfileOmega κ₀ d₀) := by
    simpa only [out] using hbase
  have h := hcomp.trans hout
  simpa only [out] using h

/-- A common deterministic measurable postprocess can only decrease the iid
output TV modulus.  This includes the canonical map into a one-point
compactification. -/
theorem probabilityTV_iid_postprocessed_output_limsup_le_profileOmega
    {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (P Q : ℕ → ProbabilityMeasure X)
    (M : ∀ n : ℕ, Mechanism X Y n)
    (f : ∀ n : ℕ, Y → Z) (hf : ∀ n, Measurable (f n))
    {ε δ : ℕ → ℝ} {κ₀ d₀ : ℝ}
    (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hκ : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ₀))
    (hκ₀ : 0 ≤ κ₀) (hκ₀1 : κ₀ ≤ 1)
    (hdlim : Tendsto
      (fun n => dpTau n (ε n) (δ n) *
        (probabilityTV (P n : Measure X) (Q n : Measure X)).toReal)
      atTop (𝓝 d₀)) :
    limsup (fun n => probabilityTV
      (((M n).postprocess (f n) (hf n)).kernel ∘ₘ iidLaw (P n : Measure X) n)
      (((M n).postprocess (f n) (hf n)).kernel ∘ₘ iidLaw (Q n : Measure X) n)) atTop ≤
      ENNReal.ofReal (dpProfileOmega κ₀ d₀) := by
  let raw : ℕ → ENNReal := fun n => probabilityTV
      ((M n).kernel ∘ₘ iidLaw (P n : Measure X) n)
      ((M n).kernel ∘ₘ iidLaw (Q n : Measure X) n)
  let post : ℕ → ENNReal := fun n => probabilityTV
      (((M n).postprocess (f n) (hf n)).kernel ∘ₘ iidLaw (P n : Measure X) n)
      (((M n).postprocess (f n) (hf n)).kernel ∘ₘ iidLaw (Q n : Measure X) n)
  have hmap (n : ℕ) (R : Measure (Dataset X n)) :
      ((M n).postprocess (f n) (hf n)).kernel ∘ₘ R =
        ((M n).kernel ∘ₘ R).map (f n) := by
    ext A hA
    rw [Measure.bind_apply hA ((M n).postprocess (f n) (hf n)).kernel.aemeasurable,
      Measure.map_apply (hf n) hA,
      Measure.bind_apply (hf n hA) (M n).kernel.aemeasurable]
    apply lintegral_congr
    intro s
    exact (M n).postprocess_event (f n) (hf n) s hA
  have htv : ∀ n, post n ≤ raw n := by
    intro n
    have h := probabilityTV_map_le
      ((M n).kernel ∘ₘ iidLaw (P n : Measure X) n)
      ((M n).kernel ∘ₘ iidLaw (Q n : Measure X) n) (f n) (hf n)
    simpa only [post, raw, hmap n] using h
  have hmono : limsup post atTop ≤ limsup raw atTop := by
    exact Filter.limsup_le_limsup (Eventually.of_forall htv)
  have hraw := probabilityTV_iid_output_limsup_le_profileOmega
    P Q M hM hε hδ hτ hκ hκ₀ hκ₀1 hdlim
  have hraw' : limsup raw atTop ≤ ENNReal.ofReal (dpProfileOmega κ₀ d₀) := by
    simpa only [raw] using hraw
  have h := hmono.trans hraw'
  simpa only [post] using h

/-- The postprocessed iid modulus also holds along a prescribed strictly
increasing sample-size subsequence. -/
theorem probabilityTV_iid_postprocessed_output_limsup_le_profileOmega_along
    {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (v : ℕ → ℕ) (hv : StrictMono v)
    (P Q : ℕ → ProbabilityMeasure X)
    (M : ∀ n : ℕ, Mechanism X Y n)
    (f : ∀ n : ℕ, Y → Z) (hf : ∀ n, Measurable (f n))
    {ε δ : ℕ → ℝ} {κ₀ d₀ : ℝ}
    (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hκ : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ₀))
    (hκ₀ : 0 ≤ κ₀) (hκ₀1 : κ₀ ≤ 1)
    (hdlim : Tendsto
      (fun n => dpTau n (ε n) (δ n) *
        (probabilityTV (P n : Measure X) (Q n : Measure X)).toReal)
      atTop (𝓝 d₀)) :
    limsup (fun n => probabilityTV
      (((M (v n)).postprocess (f (v n)) (hf (v n))).kernel ∘ₘ
        iidLaw (P (v n) : Measure X) (v n))
      (((M (v n)).postprocess (f (v n)) (hf (v n))).kernel ∘ₘ
        iidLaw (Q (v n) : Measure X) (v n))) atTop ≤
      ENNReal.ofReal (dpProfileOmega κ₀ d₀) := by
  let post : ℕ → ENNReal := fun n => probabilityTV
      (((M n).postprocess (f n) (hf n)).kernel ∘ₘ iidLaw (P n : Measure X) n)
      (((M n).postprocess (f n) (hf n)).kernel ∘ₘ iidLaw (Q n : Measure X) n)
  have hbase := probabilityTV_iid_postprocessed_output_limsup_le_profileOmega
    P Q M f hf hM hε hδ hτ hκ hκ₀ hκ₀1 hdlim
  have hsub : Tendsto v atTop atTop := hv.tendsto_atTop
  have hcomp : limsup (fun n => post (v n)) atTop ≤ limsup post atTop := by
    simpa only [Function.comp_def] using hsub.limsup_comp_le_limsup (u := post)
  have hpost : limsup post atTop ≤ ENNReal.ofReal (dpProfileOmega κ₀ d₀) := by
    simpa only [post] using hbase
  have h := hcomp.trans hpost
  simpa only [post] using h

end FormalDP

namespace FormalDP

/-- Common full-input kernel selection for a separable family of actual iid
experiments, without supplying any output limit. -/
theorem exists_actual_iid_profile_kernel_limit
    {I X Z : Type*} [PseudoMetricSpace I] [MeasurableSpace I] [BorelSpace I]
    [TopologicalSpace.SeparableSpace I] [MeasurableSpace X]
    [PseudoMetricSpace Z] [T2Space Z] [MeasurableSpace Z] [BorelSpace Z]
    [SecondCountableTopology Z] [CompactSpace Z]
    (κ : ℝ) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (P : I → ℕ → ProbabilityMeasure X) (M : ∀ n, Mechanism X Z n)
    (ε δ : ℕ → ℝ) (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hκ : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hTV : ∀ i j, Tendsto (fun n => dpTau n (ε n) (δ n) *
      (probabilityTV (P i n : Measure X) (P j n : Measure X)).toReal)
      atTop (𝓝 (dist i j))) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ ∃ K : ProfileKernel κ I Z,
      ∀ i, Tendsto (fun n => actualIidOutputLaw P M i (u n)) atTop
        (𝓝 (⟨K.kernel i, inferInstance⟩ : ProbabilityMeasure Z)) := by
  obtain ⟨D, hD, hDense⟩ := TopologicalSpace.exists_countable_dense I
  let ν : I → ℕ → ProbabilityMeasure Z := actualIidOutputLaw P M
  let μD : D → ℕ → ProbabilityMeasure Z := fun d => ν d
  let c : D → D → ℕ → ℝ≥0∞ := fun i j n =>
    recordContractionFactor (ε n)
      (probabilityTV (P i n : Measure X) (P j n : Measure X)).toReal ^ n
  let b : D → D → ℕ → ℝ≥0∞ := fun i j n =>
    recordContractionDefect (ε n) (δ n)
      (probabilityTV (P i n : Measure X) (P j n : Measure X)).toReal n
  have hcoeff (i j : D) := dpRecordContraction_factor_defect_tendsto
    (ε := ε) (δ := δ)
    (p := fun n => (probabilityTV (P i n : Measure X) (P j n : Measure X)).toReal)
    hε hδ (fun _ => ENNReal.toReal_nonneg) hτ hκ (hTV i j)
  have hc : ∀ i j : D, Tendsto (c i j) atTop
      (𝓝 (profileFactor κ (dist (i : I) (j : I)))) := by
    intro i j
    exact (continuous_fst.tendsto _).comp (hcoeff i j)
  have hb : ∀ i j : D, Tendsto (b i j) atTop
      (𝓝 (profileDefect κ (dist (i : I) (j : I)))) := by
    intro i j
    exact (continuous_snd.tendsto _).comp (hcoeff i j)
  have hineq : ∀ i j : D, ∀ᶠ n in atTop, ∀ A : Set Z, MeasurableSet A →
      (μD i n : Measure Z) A ≤ c i j n * (μD j n : Measure Z) A + b i j n := by
    intro i j
    filter_upwards [] with n
    intro A hA
    have hh := mixedIID_record_event_le
      (P i n : Measure X) (P j n : Measure X) (M n) (hM n) (hε n) (hδ n) A hA
    simpa [μD, ν, c, b, actualIidOutputLaw, mixedIIDLaw, iidLaw] using hh
  have happrox : ∀ i (d : D), limsup (fun n =>
      probabilityTV (ν i n : Measure Z) (μD d n : Measure Z)) atTop ≤
      ENNReal.ofReal (dpProfileOmega κ (dist i (d : I))) := by
    intro i d
    have hh := probabilityTV_iid_postprocessed_output_limsup_le_profileOmega
      (P i) (P d) M (fun _ => id) (fun _ => measurable_id)
      hM hε hδ hτ hκ hκ0 hκ1 (hTV i d)
    simpa [ν, μD, actualIidOutputLaw, iidOutputLaw, Mechanism.postprocess] using hh
  obtain ⟨u, hu, K, _, hall⟩ :=
    exists_common_profile_subseq_dense_kernel_of_approximating_family
      hD hDense κ hκ0 hκ1 μD c b hc hb hineq id ν happrox
  exact ⟨u, hu, K, hall⟩

/-- The exact finite output profile for any pair of input laws. The scaled
input distance is nγ TV(P,Q); zero sample size and zero budget are retained. -/
theorem iidOutputLaw_finiteProfile_event_le
    {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z] {n : ℕ}
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (M : Mechanism X Z n) {ε δ : ℝ} (hM : IsApproxDP M ε δ)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (B : Set Z) (hB : MeasurableSet B) :
    let d := dpTau n ε δ * (probabilityTV P Q).toReal
    iidOutputLaw M P B ≤
      ENNReal.ofReal (Real.exp (finiteProfileAlpha n (dpKappa ε δ) d)) *
        iidOutputLaw M Q B + ENNReal.ofReal (dpFiniteProfileDefect n ε δ d) := by
  let v := (probabilityTV P Q).toReal
  let d := dpTau n ε δ * v
  have hd : 0 ≤ d := mul_nonneg (dpTau_nonneg n hε hδ) ENNReal.toReal_nonneg
  have hbase := mixedIID_record_event_le P Q M hM hε hδ B hB
  change iidOutputLaw M P B ≤
    ENNReal.ofReal (Real.exp (finiteProfileAlpha n (dpKappa ε δ) d)) *
      iidOutputLaw M Q B + ENNReal.ofReal (dpFiniteProfileDefect n ε δ d)
  have hbase' : iidOutputLaw M P B ≤
      recordContractionFactor ε v ^ n * iidOutputLaw M Q B +
        recordContractionDefect ε δ v n := by
    simpa [iidOutputLaw, mixedIIDLaw, iidLaw, v] using hbase
  by_cases hn : n = 0
  · subst n
    simpa [d, dpTau, finiteProfileAlpha, dpFiniteProfileDefect,
      finiteProfileDefect, finiteProfileFactor, recordContractionDefect] using hbase'
  by_cases hg : dpGamma ε δ = 0
  · have hε0 : ε = 0 := by
      have he := Real.one_le_exp hε
      have he' : Real.exp ε = 1 := by unfold dpGamma at hg; linarith
      exact Real.exp_injective (by simpa using he')
    have hδ0 : δ = 0 := by simpa [hε0, dpGamma] using hg
    subst ε
    subst δ
    simpa [d, dpTau, dpGamma, dpKappa, finiteProfileAlpha, dpFiniteProfileDefect,
      finiteProfileDefect, recordContractionDefect] using hbase'
  have hκ := dpKappa_nonneg_of_ne_zero hε hδ hg
  rw [exp_finiteProfileAlpha_eq_factor n hκ hd]
  have hτne := (dpTau_pos_of_pos (Nat.pos_of_ne_zero hn) hε hδ hg).ne'
  have hv : v = d / dpTau n ε δ := by dsimp [d]; field_simp
  rw [hv, recordContractionFactor_eq_dpFiniteProfileFactor (Nat.pos_of_ne_zero hn)
      hε hδ hd hg,
    recordContractionDefect_eq_dpFiniteProfileDefect (Nat.pos_of_ne_zero hn)
      hε hδ hd hg] at hbase'
  exact hbase'

end FormalDP
