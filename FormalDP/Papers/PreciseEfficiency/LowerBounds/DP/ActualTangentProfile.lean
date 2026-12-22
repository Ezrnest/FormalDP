import FormalDP.Papers.PreciseEfficiency.LowerBounds.DP.CompactSelection
import FormalDP.Statistics.DensityModels.TangentL1
import FormalDP.Papers.PreciseEfficiency.LowerBounds.DP.Ambient

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
namespace FormalDP

set_option maxHeartbeats 1000000 in
/-- Actual tangent-profile selection along an arbitrary prescribed sample-size
subsequence.  The dense tangent directions are represented by bounded centered
scores; the arbitrary model direction is compared to them by the central
`L¹` TV expansion, and the output is allowed an arbitrary measurable
postprocessing into a compact metric space. -/
theorem exists_common_actual_tangent_profile_kernel_along
    {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [PseudoMetricSpace Z] [T2Space Z]
    [BorelSpace Z] [SecondCountableTopology Z] [CompactSpace Z]
    {μ : Measure X} {p : ℕ} {U : Set (E p)}
    (M₀ : CentralL1DensityModel μ U)
    [MeasurableSpace (TangentL1 M₀.centerLaw)]
    [BorelSpace (TangentL1 M₀.centerLaw)]
    {D : Set (TangentL1 M₀.centerLaw)}
    (hD : D.Countable) (hDense : Dense D)
    (B : D → ℝ) (g : D → X → ℝ)
    (hB : ∀ d, 0 ≤ B d)
    (hbound : ∀ d x, |g d x| ≤ B d)
    (hg : ∀ d, Measurable (g d))
    (hgi : ∀ d, Integrable (g d) M₀.centerLaw)
    (hmean : ∀ d, ∫ x, g d x ∂M₀.centerLaw = 0)
    (hcoord : ∀ d,
      halfTangentCoordinate (g d) (hgi d) (hmean d) = d)
    (M : ∀ n, Mechanism X Y n) (f : ∀ n, Y → Z)
    (hf : ∀ n, Measurable (f n))
    (ε δ : ℕ → ℝ)
    (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hκ : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (v : ℕ → ℕ) (hv : StrictMono v) :
    ∃ u : ℕ → ℕ, StrictMono u ∧
      ∃ K : ProfileKernel κ (TangentL1 M₀.centerLaw) Z,
        (∀ d : D, Tendsto (fun n =>
          actualIidOutputLaw
            (fun d n => tangentProbabilityLaw M₀.centerLaw (B d) (g d)
              (fun m => dpTau m (ε m) (δ m)) (hB d) (hbound d)
              (hg d) (hgi d) (hmean d) n)
            (fun n => (M n).postprocess (f n) (hf n)) d (v (u n))) atTop
          (𝓝 (⟨K.kernel (d : TangentL1 M₀.centerLaw), inferInstance⟩ :
            ProbabilityMeasure Z))) ∧
        (∀ h : E p, Tendsto (fun n =>
          actualIidOutputLaw
            (fun h n =>
              ⟨M₀.localLineLaw h
                (dpTau n (ε n) (δ n))⁻¹,
                M₀.localLineLaw_isProbability h
                  (dpTau n (ε n) (δ n))⁻¹⟩)
            (fun n => (M n).postprocess (f n) (hf n)) h (v (u n))) atTop
          (𝓝 (⟨K.kernel (M₀.scoreHalfTangentCoordinate h), inferInstance⟩ :
            ProbabilityMeasure Z))) := by
  let τ : ℕ → ℝ := fun n => dpTau n (ε n) (δ n)
  let Mc : ∀ n, Mechanism X Z n := fun n =>
    (M n).postprocess (f n) (hf n)
  have hMc : ∀ n, IsApproxDP (Mc n) (ε n) (δ n) := by
    intro n
    exact IsApproxDP.postprocess (M n) (hM n) (f n) (hf n)
  let P : E p → ℕ → ProbabilityMeasure X := fun h n =>
    ⟨M₀.localLineLaw h (τ n)⁻¹,
      M₀.localLineLaw_isProbability h (τ n)⁻¹⟩
  let Q : D → ℕ → ProbabilityMeasure X := fun d n =>
    tangentProbabilityLaw M₀.centerLaw (B d) (g d) τ (hB d)
      (hbound d) (hg d) (hgi d) (hmean d) n
  let μD : D → ℕ → ProbabilityMeasure Z := fun d n =>
    actualIidOutputLaw Q Mc d n
  let ν : E p → ℕ → ProbabilityMeasure Z := fun h n =>
    actualIidOutputLaw P Mc h n
  let c : D → D → ℕ → ENNReal := fun i j n =>
    recordContractionFactor (ε n)
      (probabilityTV (Q i n : Measure X) (Q j n : Measure X)).toReal ^ n
  let b : D → D → ℕ → ENNReal := fun i j n =>
    recordContractionDefect (ε n) (δ n)
      (probabilityTV (Q i n : Measure X) (Q j n : Measure X)).toReal n
  have hpair : ∀ i j : D, Tendsto
      (fun n => τ n *
        (probabilityTV (Q i n : Measure X) (Q j n : Measure X)).toReal)
      atTop (𝓝 (dist (i : TangentL1 M₀.centerLaw) (j : TangentL1 M₀.centerLaw))) := by
    intro i j
    have hlim := tangentProbabilityLaw_scaledTV_tendsto_dist
      (μ := M₀.centerLaw) (g := g i) (k := g j) (B := B i) (C := B j)
      (τ := τ) (hB i) (hB j) (hbound i) (hbound j) (hg i) (hg j)
      (hgi i) (hgi j) (hmean i) (hmean j) hτ
    simpa [Q, hcoord i, hcoord j] using hlim
  have hc : ∀ i j : D, Tendsto (c i j) atTop
      (𝓝 (profileFactor κ (dist (i : TangentL1 M₀.centerLaw)
        (j : TangentL1 M₀.centerLaw)))) := by
    intro i j
    have hp : ∀ n, 0 ≤
        (probabilityTV (Q i n : Measure X) (Q j n : Measure X)).toReal := by
      intro n
      exact ENNReal.toReal_nonneg
    have hpair' := dpRecordContraction_factor_defect_tendsto
      (ε := ε) (δ := δ)
      (p := fun n =>
        (probabilityTV (Q i n : Measure X) (Q j n : Measure X)).toReal)
      (κ₀ := κ) (d₀ := dist (i : TangentL1 M₀.centerLaw)
        (j : TangentL1 M₀.centerLaw)) hε hδ hp hτ hκ (hpair i j)
    have hfst := (continuous_fst.tendsto
      (profileFactor κ (dist (i : TangentL1 M₀.centerLaw)
        (j : TangentL1 M₀.centerLaw)),
       profileDefect κ (dist (i : TangentL1 M₀.centerLaw)
        (j : TangentL1 M₀.centerLaw)))).comp hpair'
    simpa [c, Function.comp_def] using hfst
  have hb : ∀ i j : D, Tendsto (b i j) atTop
      (𝓝 (profileDefect κ (dist (i : TangentL1 M₀.centerLaw)
        (j : TangentL1 M₀.centerLaw)))) := by
    intro i j
    have hp : ∀ n, 0 ≤
        (probabilityTV (Q i n : Measure X) (Q j n : Measure X)).toReal := by
      intro n
      exact ENNReal.toReal_nonneg
    have hpair' := dpRecordContraction_factor_defect_tendsto
      (ε := ε) (δ := δ)
      (p := fun n =>
        (probabilityTV (Q i n : Measure X) (Q j n : Measure X)).toReal)
      (κ₀ := κ) (d₀ := dist (i : TangentL1 M₀.centerLaw)
        (j : TangentL1 M₀.centerLaw)) hε hδ hp hτ hκ (hpair i j)
    have hsnd := (continuous_snd.tendsto
      (profileFactor κ (dist (i : TangentL1 M₀.centerLaw)
        (j : TangentL1 M₀.centerLaw)),
       profileDefect κ (dist (i : TangentL1 M₀.centerLaw)
        (j : TangentL1 M₀.centerLaw)))).comp hpair'
    simpa [b, Function.comp_def] using hsnd
  have hineq : ∀ (i j : D), ∀ᶠ n in atTop,
      ∀ A : Set Z, MeasurableSet A →
        (μD i n : Measure Z) A ≤ c i j n * (μD j n : Measure Z) A + b i j n := by
    intro i j
    filter_upwards [] with n
    intro A hA
    have hbase := mixedIID_record_event_le
      (Q i n : Measure X) (Q j n : Measure X) (Mc n)
      (hMc n) (hε n) (hδ n) A hA
    change ((Mc n).kernel ∘ₘ iidLaw (Q i n : Measure X) n) A ≤
      recordContractionFactor (ε n)
        (probabilityTV (Q i n : Measure X) (Q j n : Measure X)).toReal ^ n *
        ((Mc n).kernel ∘ₘ iidLaw (Q j n : Measure X) n) A +
      recordContractionDefect (ε n) (δ n)
        (probabilityTV (Q i n : Measure X) (Q j n : Measure X)).toReal n
    simpa [μD, c, b, actualIidOutputLaw, mixedIIDLaw, iidLaw] using hbase
  have hTV : ∀ (h : E p) (d : D), limsup
      (fun n => probabilityTV (ν h n : Measure Z)
        (μD d n : Measure Z)) atTop ≤
        ENNReal.ofReal (dpProfileOmega κ
          (dist (M₀.scoreHalfTangentCoordinate h)
            (d : TangentL1 M₀.centerLaw))) := by
    intro h d
    have hdlim : Tendsto (fun n => τ n *
        (probabilityTV (P h n : Measure X) (Q d n : Measure X)).toReal)
        atTop (𝓝 (dist (M₀.scoreHalfTangentCoordinate h)
          (d : TangentL1 M₀.centerLaw))) := by
      rw [← hcoord d]
      have hlim := M₀.probabilityTV_tangentLaw_scaled_tendsto_coordinate_dist
        h (g d) (B d) τ (hB d) (hbound d) (hg d) (hgi d) (hmean d) hτ
      simpa [P, Q, τ, CentralL1DensityModel.localLineLaw, CentralL1DensityModel.centerLaw, hcoord d] using hlim
    have hlim := probabilityTV_iid_postprocessed_output_limsup_le_profileOmega
      (P h) (Q d) M f hf hM hε hδ hτ hκ hκ0 hκ1 hdlim
    simpa [ν, μD, Mc, actualIidOutputLaw] using hlim
  obtain ⟨u, hu, K, hdense, hall⟩ :=
    exists_common_profile_subseq_dense_kernel_of_approximating_family_along
      hD hDense v hv κ hκ0 hκ1 μD c b hc hb hineq
      (M₀.scoreHalfTangentCoordinate) ν hTV
  refine ⟨u, hu, K, ?_, ?_⟩
  · intro d
    simpa [μD, Q, Mc, actualIidOutputLaw, τ] using hdense d
  · intro h
    simpa [ν, P, Mc, actualIidOutputLaw, τ] using hall h

end FormalDP

namespace FormalDP

set_option maxHeartbeats 1000000 in
/-- One-point compactification wrapper for the actual tangent-profile
selection. -/
theorem exists_common_actual_tangent_profile_kernel_onePoint_along
    {X : Type*} [MeasurableSpace X] {d : ℕ}
    {μ : Measure X} {p : ℕ} {U : Set (E p)}
    (M₀ : CentralL1DensityModel μ U)
    [MeasurableSpace (TangentL1 M₀.centerLaw)]
    [BorelSpace (TangentL1 M₀.centerLaw)]
    {D : Set (TangentL1 M₀.centerLaw)}
    (hD : D.Countable) (hDense : Dense D)
    (B : D → ℝ) (g : D → X → ℝ)
    (hB : ∀ d, 0 ≤ B d)
    (hbound : ∀ d x, |g d x| ≤ B d)
    (hg : ∀ d, Measurable (g d))
    (hgi : ∀ d, Integrable (g d) M₀.centerLaw)
    (hmean : ∀ d, ∫ x, g d x ∂M₀.centerLaw = 0)
    (hcoord : ∀ d,
      halfTangentCoordinate (g d) (hgi d) (hmean d) = d)
    (M : ∀ n, Mechanism X (Fin d → ℝ) n)
    (ε δ : ℕ → ℝ)
    (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hκ : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (v : ℕ → ℕ) (hv : StrictMono v) :
    ∃ u : ℕ → ℕ, StrictMono u ∧
      ∃ K : ProfileKernel κ (TangentL1 M₀.centerLaw)
          (OnePoint (Fin d → ℝ)),
        (∀ e : D, Tendsto (fun n =>
          onePointMap (actualIidOutputLaw
            (fun e n => tangentProbabilityLaw M₀.centerLaw (B e) (g e)
              (fun m => dpTau m (ε m) (δ m)) (hB e) (hbound e)
              (hg e) (hgi e) (hmean e) n)
            M e (v (u n)))) atTop
          (𝓝 (⟨K.kernel (e : TangentL1 M₀.centerLaw), inferInstance⟩ :
            ProbabilityMeasure (OnePoint (Fin d → ℝ))))) ∧
        (∀ h : E p, Tendsto (fun n =>
          onePointMap (actualIidOutputLaw
            (fun h n =>
              ⟨M₀.localLineLaw h
                (dpTau n (ε n) (δ n))⁻¹,
                M₀.localLineLaw_isProbability h
                  (dpTau n (ε n) (δ n))⁻¹⟩)
            M h (v (u n)))) atTop
          (𝓝 (⟨K.kernel (M₀.scoreHalfTangentCoordinate h), inferInstance⟩ :
            ProbabilityMeasure (OnePoint (Fin d → ℝ))))) := by
  let m : MetricSpace (OnePoint (Fin d → ℝ)) :=
    TopologicalSpace.metrizableSpaceMetric (OnePoint (Fin d → ℝ))
  let htop : (inferInstance : TopologicalSpace (OnePoint (Fin d → ℝ))) =
      @UniformSpace.toTopologicalSpace
        (OnePoint (Fin d → ℝ))
        (@PseudoMetricSpace.toUniformSpace
          (OnePoint (Fin d → ℝ)) m.toPseudoMetricSpace) := by
    rfl
  letI : MetricSpace (OnePoint (Fin d → ℝ)) := m.replaceTopology htop
  let r : ∀ _ : ℕ, (Fin d → ℝ) → OnePoint (Fin d → ℝ) := fun _ z => z
  have hr : ∀ n, Measurable (r n) := by
    intro n
    exact OnePoint.continuous_coe.measurable
  obtain ⟨u, hu, K, hdense, hall⟩ :=
    exists_common_actual_tangent_profile_kernel_along
      M₀ hD hDense B g hB hbound hg hgi hmean hcoord M r hr
      ε δ hM hε hδ hτ hκ hκ0 hκ1 v hv
  let P : E p → ℕ → ProbabilityMeasure X := fun h n =>
    ⟨M₀.localLineLaw h (dpTau n (ε n) (δ n))⁻¹,
      M₀.localLineLaw_isProbability h (dpTau n (ε n) (δ n))⁻¹⟩
  let Q : D → ℕ → ProbabilityMeasure X := fun e n =>
    tangentProbabilityLaw M₀.centerLaw (B e) (g e)
      (fun m => dpTau m (ε m) (δ m)) (hB e) (hbound e)
      (hg e) (hgi e) (hmean e) n
  let Mc : ∀ n, Mechanism X (OnePoint (Fin d → ℝ)) n := fun n =>
    (M n).postprocess (r n) (hr n)
  have heqP : ∀ h n,
      actualIidOutputLaw P Mc h n = onePointMap (actualIidOutputLaw P M h n) := by
    intro h n
    apply Subtype.ext
    change iidOutputLaw ((M n).postprocess (r n) (hr n))
        (P h n : Measure X) =
      (iidOutputLaw (M n) (P h n : Measure X)).map (r n)
    unfold iidOutputLaw Mechanism.postprocess
    rw [← Measure.map_comp _ _ (hr n)]
  have heqQ : ∀ e n,
      actualIidOutputLaw Q Mc e n = onePointMap (actualIidOutputLaw Q M e n) := by
    intro e n
    apply Subtype.ext
    change iidOutputLaw ((M n).postprocess (r n) (hr n))
        (Q e n : Measure X) =
      (iidOutputLaw (M n) (Q e n : Measure X)).map (r n)
    unfold iidOutputLaw Mechanism.postprocess
    rw [← Measure.map_comp _ _ (hr n)]
  refine ⟨u, hu, K, ?_, ?_⟩
  · intro e
    have he := hdense e
    apply he.congr'
    filter_upwards [] with n
    rw [show actualIidOutputLaw Q Mc e (v (u n)) =
      onePointMap (actualIidOutputLaw Q M e (v (u n))) by
      exact heqQ e (v (u n))]
  · intro h
    have hh := hall h
    apply hh.congr'
    filter_upwards [] with n
    rw [show actualIidOutputLaw
          (fun h n =>
            ⟨M₀.localLineLaw h
              (dpTau n (ε n) (δ n))⁻¹,
              M₀.localLineLaw_isProbability h
                (dpTau n (ε n) (δ n))⁻¹⟩)
          Mc h (v (u n)) =
      onePointMap (actualIidOutputLaw
        (fun h n =>
          ⟨M₀.localLineLaw h
            (dpTau n (ε n) (δ n))⁻¹,
            M₀.localLineLaw_isProbability h
              (dpTau n (ε n) (δ n))⁻¹⟩)
        M h (v (u n))) by
      exact heqP h (v (u n))]

end FormalDP

namespace FormalDP

/-- Actual tangent-profile selection with the bounded centered dense family
chosen internally from the Standard-Borel central law. -/
theorem exists_common_actual_tangent_profile_kernel_along_of_centralL1
    {X Y Z : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] [PseudoMetricSpace Z]
    [T2Space Z] [BorelSpace Z] [SecondCountableTopology Z] [CompactSpace Z]
    {μ : Measure X} {p : ℕ} {U : Set (E p)}
    (M₀ : CentralL1DensityModel μ U)
    [MeasurableSpace (TangentL1 M₀.centerLaw)]
    [BorelSpace (TangentL1 M₀.centerLaw)]
    (M : ∀ n : ℕ, Mechanism X Y n) (f : ∀ n : ℕ, Y → Z)
    (hf : ∀ n, Measurable (f n))
    (ε δ : ℕ → ℝ)
    (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hκ : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (v : ℕ → ℕ) (hv : StrictMono v) :
    ∃ u : ℕ → ℕ, StrictMono u ∧
      ∃ K : ProfileKernel κ (TangentL1 M₀.centerLaw) Z,
        ∀ h : E p, Tendsto (fun n =>
          actualIidOutputLaw
            (fun h n =>
              ⟨M₀.localLineLaw h
                (dpTau n (ε n) (δ n))⁻¹,
                M₀.localLineLaw_isProbability h
                  (dpTau n (ε n) (δ n))⁻¹⟩)
            (fun n => (M n).postprocess (f n) (hf n)) h (v (u n))) atTop
          (𝓝 (⟨K.kernel (M₀.scoreHalfTangentCoordinate h), inferInstance⟩ :
            ProbabilityMeasure Z)) := by
  obtain ⟨D, hD, hDense, hrep⟩ :=
    exists_countable_dense_actual_half_centered (μ := M₀.centerLaw)
  have hrep' : ∀ d : D, ∃ g : X → ℝ, Measurable g ∧
      (∃ C, ∀ x, ‖g x‖ ≤ C) ∧
      (∃ hg : MemLp g 1 M₀.centerLaw,
        ∃ hmean : (∫ x, g x ∂M₀.centerLaw) = 0,
        MemLp.toLp g hg =
            (2 : ℝ) • ((d : TangentL1 M₀.centerLaw) : Lp ℝ 1 M₀.centerLaw) ∧
          halfTangentCoordinate g (hg.integrable (by norm_num))
              hmean = d) := by
    intro d
    exact hrep d d.property
  choose g hgmeas hrest using hrep'
  choose C hC using fun d : D => (hrest d).1
  choose hgLp hmean htoLp hcoord using fun d : D => (hrest d).2
  let B : D → ℝ := fun d => max (C d) 0
  have hB : ∀ d, 0 ≤ B d := by
    intro d
    dsimp [B]
    exact le_max_right _ _
  have hbound : ∀ d x, |g d x| ≤ B d := by
    intro d x
    have hx : |g d x| ≤ C d := by
      simpa only [Real.norm_eq_abs] using hC d x
    exact hx.trans (le_max_left _ _)
  have hgi : ∀ d, Integrable (g d) M₀.centerLaw := by
    intro d
    exact (hgLp d).integrable (by norm_num)
  have hmean' : ∀ d, ∫ x, g d x ∂M₀.centerLaw = 0 := hmean
  have hcoord' : ∀ d,
      halfTangentCoordinate (g d) (hgi d) (hmean' d) = d := by
    intro d
    simpa [hgi, hmean'] using hcoord d
  obtain ⟨u, hu, K, _hdense, hall⟩ :=
    exists_common_actual_tangent_profile_kernel_along
      M₀ hD hDense B g hB hbound hgmeas hgi hmean' hcoord' M f hf
      ε δ hM hε hδ hτ hκ hκ0 hκ1 v hv
  refine ⟨u, hu, K, ?_⟩
  intro h
  exact hall h

end FormalDP
