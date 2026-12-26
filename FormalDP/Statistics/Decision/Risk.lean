import FormalDP.Statistics.Decision.QuadraticRisk
import FormalDP.Statistics.DQM.Comparison.Central
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Risk bounds and transfer between experiments

Fourth moments control localization errors. Total variation bounds transfer
bounded risks between experiments. Centered readouts express the local risks.
-/

section

/-! Nonnegative risk bounds by a good localization event and a bounded loss
on its complement. All integrals remain extended nonnegative integrals. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace FormalDP
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Uniform good-event risk plus a global bound controls the full expectation.
This also permits infinite constants and does not assume integrability. -/
theorem lintegral_le_good_add_bad (ν : Measure Ω) [IsProbabilityMeasure ν]
    (f : Ω → ℝ≥0∞) {A : Set Ω} (hA : MeasurableSet A) (C B : ℝ≥0∞)
    (hgood : ∀ t ∈ A, f t ≤ C) (hbound : ∀ t, f t ≤ B) :
    (∫⁻ t, f t ∂ν) ≤ C + B * ν Aᶜ := by
  classical
  calc
    _ ≤ ∫⁻ t, C + Aᶜ.indicator (fun _ => B) t ∂ν := by
      apply lintegral_mono
      intro t
      by_cases ht : t ∈ A
      · simpa [ht] using hgood t ht
      · exact (hbound t).trans (by simp [ht])
    _ = C + B * ν Aᶜ := by
      rw [lintegral_add_left measurable_const, lintegral_const,
        lintegral_indicator hA.compl, setLIntegral_const]
      simp

/-- A quadratic loss restricted to a distance tail is bounded by the fourth
moment, without any integrability or probability-measure assumption. -/
theorem lintegral_quadratic_tail_le_fourthMoment
    {T : Type*} [MeasurableSpace T] (μ : Measure T)
    (d : T → ℝ) (hd : Measurable d) {r A B : ℝ}
    (hr : 0 < r) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (∫⁻ t in {t | r < d t}, ENNReal.ofReal (A * d t ^ 2 + B) ∂μ) ≤
      ENNReal.ofReal (A / r ^ 2 + B / r ^ 4) * ∫⁻ t, ENNReal.ofReal (d t ^ 4) ∂μ := by
  have hset : MeasurableSet {t | r < d t} := measurableSet_lt measurable_const hd
  have hC : 0 ≤ A / r ^ 2 + B / r ^ 4 := by positivity
  have hpoint (t : T) (ht : r < d t) :
      A * d t ^ 2 + B ≤ (A / r ^ 2 + B / r ^ 4) * d t ^ 4 := by
    have h2 : r ^ 2 ≤ d t ^ 2 := pow_le_pow_left₀ hr.le ht.le 2
    have h4 : r ^ 4 ≤ d t ^ 4 := pow_le_pow_left₀ hr.le ht.le 4
    have hsq : d t ^ 2 ≤ d t ^ 4 / r ^ 2 := by
      apply (le_div_iff₀ (by positivity : 0 < r ^ 2)).mpr
      nlinarith [mul_nonneg (sq_nonneg (d t)) (sub_nonneg.mpr h2)]
    have hone : 1 ≤ d t ^ 4 / r ^ 4 := by
      apply (le_div_iff₀ (by positivity : 0 < r ^ 4)).mpr
      simpa using h4
    calc
      _ ≤ A * (d t ^ 4 / r ^ 2) + B * (d t ^ 4 / r ^ 4) :=
        add_le_add (mul_le_mul_of_nonneg_left hsq hA)
          (by simpa using mul_le_mul_of_nonneg_left hone hB)
      _ = _ := by ring
  calc
    _ ≤ ∫⁻ t in {t | r < d t},
        ENNReal.ofReal (A / r ^ 2 + B / r ^ 4) * ENNReal.ofReal (d t ^ 4) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hset] with t ht
      rw [← ENNReal.ofReal_mul hC]
      exact ENNReal.ofReal_le_ofReal (hpoint t ht)
    _ = ENNReal.ofReal (A / r ^ 2 + B / r ^ 4) *
        ∫⁻ t in {t | r < d t}, ENNReal.ofReal (d t ^ 4) ∂μ :=
      lintegral_const_mul _ ((hd.pow_const 4).ennreal_ofReal)
    _ ≤ _ := mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _)

/-- A local risk bound and a quadratic bound off the localization event give
a fourth-moment remainder. The local bound may vary with the pilot, and all
integrals remain extended-valued. -/
theorem lintegral_le_localRisk_add_fourthMoment
    {T : Type*} [MeasurableSpace T] (μ : Measure T)
    (f g : T → ℝ≥0∞) (hg : Measurable g) (d : T → ℝ) (hd : Measurable d)
    {r A B : ℝ} (hr : 0 < r) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hgood : ∀ t, d t ≤ r → f t ≤ g t)
    (hbad : ∀ t, r < d t → f t ≤ ENNReal.ofReal (A * d t ^ 2 + B)) :
    (∫⁻ t, f t ∂μ) ≤ (∫⁻ t, g t ∂μ) +
      ENNReal.ofReal (A / r ^ 2 + B / r ^ 4) * ∫⁻ t, ENNReal.ofReal (d t ^ 4) ∂μ := by
  classical
  have hset : MeasurableSet {t | r < d t} := measurableSet_lt measurable_const hd
  calc
    _ ≤ ∫⁻ t, g t + ({t | r < d t}).indicator
        (fun t => ENNReal.ofReal (A * d t ^ 2 + B)) t ∂μ := by
      apply lintegral_mono
      intro t
      by_cases ht : r < d t
      · exact (hbad t ht).trans (by simp [ht])
      · simpa [ht] using hgood t (le_of_not_gt ht)
    _ = (∫⁻ t, g t ∂μ) +
        ∫⁻ t in {t | r < d t}, ENNReal.ofReal (A * d t ^ 2 + B) ∂μ := by
      rw [lintegral_add_left hg, lintegral_indicator hset]
    _ ≤ _ := add_le_add le_rfl (lintegral_quadratic_tail_le_fourthMoment μ d hd hr hA hB)

/-- On a compact parameter space, a continuous benchmark changes in mean
by at most an arbitrary tolerance plus a fixed multiple of localization
fourth risk. The constant is uniform in both the true point and pilot law. -/
theorem lintegral_continuous_difference_le_fourthMoment
    {T : Type*} [PseudoMetricSpace T] [CompactSpace T]
    [MeasurableSpace T] [BorelSpace T] (C : T → ℝ) (hC : Continuous C) :
    ∀ e > 0, ∃ A ≥ 0, ∀ μ : ProbabilityMeasure T, ∀ θ : T,
      (∫⁻ t, ENNReal.ofReal |C t - C θ| ∂(μ : Measure T)) ≤
        ENNReal.ofReal e + ENNReal.ofReal A *
          ∫⁻ t, ENNReal.ofReal (dist t θ ^ 4) ∂(μ : Measure T) := by
  intro e he
  obtain ⟨B, hB⟩ := (isCompact_univ : IsCompact (Set.univ : Set T)).exists_bound_of_continuousOn
    hC.continuousOn
  have hbound (t : T) : |C t| ≤ max B 0 := by
    have hi : |C t| ≤ B := by simpa only [Real.norm_eq_abs] using hB t (Set.mem_univ t)
    exact hi.trans (le_max_left _ _)
  obtain ⟨r, hr, hlocal⟩ := Metric.uniformContinuous_iff_le.mp
    (CompactSpace.uniformContinuous_of_continuous hC) e he
  refine ⟨2 * max B 0 / r ^ 4, by positivity, ?_⟩
  intro μ θ
  have hgood (t : T) (ht : dist t θ ≤ r) : ENNReal.ofReal |C t - C θ| ≤ ENNReal.ofReal e := by
    apply ENNReal.ofReal_le_ofReal
    simpa only [Real.dist_eq] using hlocal ht
  have hbad (t : T) (_ht : r < dist t θ) :
      ENNReal.ofReal |C t - C θ| ≤ ENNReal.ofReal (0 * dist t θ ^ 2 + 2 * max B 0) := by
    apply ENNReal.ofReal_le_ofReal
    have hi := norm_sub_le (C t) (C θ)
    simp only [Real.norm_eq_abs] at hi
    linarith [hbound t, hbound θ]
  have hi := lintegral_le_localRisk_add_fourthMoment (μ : Measure T)
    (fun t => ENNReal.ofReal |C t - C θ|) (fun _ => ENNReal.ofReal e) measurable_const
    (fun t => dist t θ) (measurable_id.dist measurable_const) hr
    (by norm_num : (0 : ℝ) ≤ 0) (by positivity : 0 ≤ 2 * max B 0) hgood hbad
  simpa only [lintegral_const, measure_univ, mul_one, zero_div, zero_add] using hi

/-- Compact continuity admits a uniform fourth-power modulus with any fixed
positive additive tolerance. -/
theorem continuous_difference_le_fourthPower
    {T : Type*} [PseudoMetricSpace T] [CompactSpace T]
    [MeasurableSpace T] [BorelSpace T] (C : T → ℝ) (hC : Continuous C) :
    ∀ e > 0, ∃ A ≥ 0, ∀ t θ : T, |C t - C θ| ≤ e + A * dist t θ ^ 4 := by
  intro e he
  obtain ⟨A, hA, hb⟩ := lintegral_continuous_difference_le_fourthMoment C hC e he
  refine ⟨A, hA, ?_⟩
  intro t θ
  have hh := hb (⟨Measure.dirac t, inferInstance⟩ : ProbabilityMeasure T) θ
  have hm₁ : Measurable (fun x => ENNReal.ofReal |C x - C θ|) := by fun_prop
  have hm₂ : Measurable (fun x : T => ENNReal.ofReal (dist x θ ^ 4)) := by fun_prop
  simp only [ProbabilityMeasure.coe_mk, lintegral_dirac' _ hm₁, lintegral_dirac' _ hm₂] at hh
  rw [← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_add he.le (by positivity)] at hh
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh

/-- Uniformly vanishing fourth localization risk makes every continuous
compact-space benchmark converge in mean, uniformly in the true parameter. -/
theorem lintegral_continuous_difference_uniform_of_fourthMoment
    {T : Type*} [PseudoMetricSpace T] [CompactSpace T]
    [MeasurableSpace T] [BorelSpace T]
    (μ : ℕ → T → ProbabilityMeasure T) (a : ℕ → ℝ)
    (ha : Filter.Tendsto a Filter.atTop (nhds 0))
    (hm : ∀ᶠ n in Filter.atTop, ∀ θ,
      (∫⁻ t, ENNReal.ofReal (dist t θ ^ 4) ∂(μ n θ : Measure T)) ≤ ENNReal.ofReal (a n))
    (C : T → ℝ) (hC : Continuous C) :
    ∀ e > 0, ∀ᶠ n in Filter.atTop, ∀ θ,
      (∫⁻ t, ENNReal.ofReal |C t - C θ| ∂(μ n θ : Measure T)) ≤ ENNReal.ofReal e := by
  intro e he
  obtain ⟨A, hA, hbound⟩ := lintegral_continuous_difference_le_fourthMoment C hC (e / 2) (half_pos he)
  have hs : Filter.Tendsto (fun n => A * a n) Filter.atTop (nhds 0) := by
    simpa using ha.const_mul A
  filter_upwards [hm, hs.eventually (eventually_lt_nhds (half_pos he))] with n hn hsmall
  intro θ
  have hmom : ENNReal.ofReal A *
      (∫⁻ t, ENNReal.ofReal (dist t θ ^ 4) ∂(μ n θ : Measure T)) ≤ ENNReal.ofReal (e / 2) := by
    calc
      _ ≤ ENNReal.ofReal A * ENNReal.ofReal (a n) := mul_le_mul' le_rfl (hn θ)
      _ = ENNReal.ofReal (A * a n) := (ENNReal.ofReal_mul hA).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hsmall.le
  calc
    _ ≤ ENNReal.ofReal (e / 2) + ENNReal.ofReal A *
        ∫⁻ t, ENNReal.ofReal (dist t θ ^ 4) ∂(μ n θ : Measure T) := hbound (μ n θ) θ
    _ ≤ ENNReal.ofReal (e / 2) + ENNReal.ofReal (e / 2) := add_le_add le_rfl hmom
    _ = ENNReal.ofReal e := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

/-- Jointly continuous losses of the random pilot and the true point admit
the same fourth-moment control as one-variable benchmarks. -/
theorem lintegral_continuous_diagonal_difference_le_fourthMoment
    {T : Type*} [PseudoMetricSpace T] [CompactSpace T] [SecondCountableTopology T]
    [MeasurableSpace T] [BorelSpace T] (C : T × T → ℝ) (hC : Continuous C) :
    ∀ e > 0, ∃ A ≥ 0, ∀ μ : ProbabilityMeasure T, ∀ θ : T,
      (∫⁻ t, ENNReal.ofReal |C (t, θ) - C (θ, θ)| ∂(μ : Measure T)) ≤
        ENNReal.ofReal e + ENNReal.ofReal A *
          ∫⁻ t, ENNReal.ofReal (dist t θ ^ 4) ∂(μ : Measure T) := by
  intro e he
  obtain ⟨A, hA, hb⟩ := lintegral_continuous_difference_le_fourthMoment C hC e he
  refine ⟨A, hA, ?_⟩
  intro μ θ
  have hmap : Measurable (fun t : T => (t, θ)) := measurable_id.prodMk measurable_const
  have hi := hb (μ.map (fun t => (t, θ))) (θ, θ)
  change (∫⁻ x, ENNReal.ofReal |C x - C (θ, θ)| ∂(μ : Measure T).map (fun t => (t, θ))) ≤
    ENNReal.ofReal e + ENNReal.ofReal A *
      ∫⁻ x, ENNReal.ofReal (dist x (θ, θ) ^ 4) ∂(μ : Measure T).map (fun t => (t, θ)) at hi
  rw [lintegral_map (by fun_prop) hmap, lintegral_map (by fun_prop) hmap] at hi
  simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using hi

/-- A fourth-moment consistent pilot makes a jointly continuous sampling
loss converge in mean to its diagonal value, uniformly in the true point. -/
theorem lintegral_continuous_diagonal_difference_uniform_of_fourthMoment
    {T : Type*} [PseudoMetricSpace T] [CompactSpace T] [SecondCountableTopology T]
    [MeasurableSpace T] [BorelSpace T]
    (μ : ℕ → T → ProbabilityMeasure T) (a : ℕ → ℝ)
    (ha : Filter.Tendsto a Filter.atTop (nhds 0))
    (hm : ∀ᶠ n in Filter.atTop, ∀ θ,
      (∫⁻ t, ENNReal.ofReal (dist t θ ^ 4) ∂(μ n θ : Measure T)) ≤ ENNReal.ofReal (a n))
    (C : T × T → ℝ) (hC : Continuous C) :
    ∀ e > 0, ∀ᶠ n in Filter.atTop, ∀ θ,
      (∫⁻ t, ENNReal.ofReal |C (t, θ) - C (θ, θ)| ∂(μ n θ : Measure T)) ≤
        ENNReal.ofReal e := by
  intro e he
  obtain ⟨A, hA, hb⟩ := lintegral_continuous_diagonal_difference_le_fourthMoment C hC
    (e / 2) (half_pos he)
  have hs : Filter.Tendsto (fun n => A * a n) Filter.atTop (nhds 0) := by
    simpa using ha.const_mul A
  filter_upwards [hm, hs.eventually (eventually_lt_nhds (half_pos he))] with n hn hsmall
  intro θ
  calc
    _ ≤ ENNReal.ofReal (e / 2) + ENNReal.ofReal A *
        ∫⁻ t, ENNReal.ofReal (dist t θ ^ 4) ∂(μ n θ : Measure T) := hb (μ n θ) θ
    _ ≤ ENNReal.ofReal (e / 2) + ENNReal.ofReal A * ENNReal.ofReal (a n) :=
      add_le_add le_rfl (mul_le_mul' le_rfl (hn θ))
    _ ≤ ENNReal.ofReal (e / 2) + ENNReal.ofReal (e / 2) := by
      rw [← ENNReal.ofReal_mul hA]
      exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal hsmall.le)
    _ = ENNReal.ofReal e := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

/-- A jointly continuous nonnegative diagonal benchmark bounds the mean
sampling loss, with a quantitative fourth-moment remainder. -/
theorem lintegral_continuous_diagonal_le_fourthMoment
    {T : Type*} [PseudoMetricSpace T] [CompactSpace T] [SecondCountableTopology T]
    [MeasurableSpace T] [BorelSpace T] (C : T × T → ℝ) (hC : Continuous C)
    (hC0 : ∀ θ, 0 ≤ C (θ, θ)) :
    ∀ e > 0, ∃ A ≥ 0, ∀ μ : ProbabilityMeasure T, ∀ θ : T,
      (∫⁻ t, ENNReal.ofReal (C (t, θ)) ∂(μ : Measure T)) ≤
        ENNReal.ofReal (C (θ, θ) + e) + ENNReal.ofReal A *
          ∫⁻ t, ENNReal.ofReal (dist t θ ^ 4) ∂(μ : Measure T) := by
  intro e he
  obtain ⟨A, hA, hb⟩ := lintegral_continuous_diagonal_difference_le_fourthMoment C hC e he
  refine ⟨A, hA, ?_⟩
  intro μ θ
  calc
    _ ≤ ∫⁻ t, ENNReal.ofReal (C (θ, θ)) + ENNReal.ofReal |C (t, θ) - C (θ, θ)| ∂(μ : Measure T) := by
      apply lintegral_mono
      intro t
      change ENNReal.ofReal (C (t, θ)) ≤
        ENNReal.ofReal (C (θ, θ)) + ENNReal.ofReal |C (t, θ) - C (θ, θ)|
      rw [← ENNReal.ofReal_add (hC0 θ) (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (C (t, θ) - C (θ, θ))])
    _ = ENNReal.ofReal (C (θ, θ)) +
        ∫⁻ t, ENNReal.ofReal |C (t, θ) - C (θ, θ)| ∂(μ : Measure T) := by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal (C (θ, θ)) + (ENNReal.ofReal e + ENNReal.ofReal A *
        ∫⁻ t, ENNReal.ofReal (dist t θ ^ 4) ∂(μ : Measure T)) := add_le_add le_rfl (hb μ θ)
    _ = _ := by rw [← add_assoc, ← ENNReal.ofReal_add (hC0 θ) he.le]

/-- A nonnegative continuous efficiency benchmark can be evaluated at the
true point instead of the random pilot, with uniform additive error. -/
theorem lintegral_continuous_le_of_fourthMoment
    {T : Type*} [PseudoMetricSpace T] [CompactSpace T]
    [MeasurableSpace T] [BorelSpace T]
    (μ : ℕ → T → ProbabilityMeasure T) (a : ℕ → ℝ)
    (ha : Filter.Tendsto a Filter.atTop (nhds 0))
    (hm : ∀ᶠ n in Filter.atTop, ∀ θ,
      (∫⁻ t, ENNReal.ofReal (dist t θ ^ 4) ∂(μ n θ : Measure T)) ≤ ENNReal.ofReal (a n))
    (C : T → ℝ) (hC : Continuous C) (hC0 : ∀ t, 0 ≤ C t) :
    ∀ e > 0, ∀ᶠ n in Filter.atTop, ∀ θ,
      (∫⁻ t, ENNReal.ofReal (C t) ∂(μ n θ : Measure T)) ≤ ENNReal.ofReal (C θ + e) := by
  intro e he
  filter_upwards [lintegral_continuous_difference_uniform_of_fourthMoment μ a ha hm C hC e he]
    with n hn
  intro θ
  calc
    _ ≤ ∫⁻ t, ENNReal.ofReal (C θ) + ENNReal.ofReal |C t - C θ| ∂(μ n θ : Measure T) := by
      apply lintegral_mono
      intro t
      change ENNReal.ofReal (C t) ≤ ENNReal.ofReal (C θ) + ENNReal.ofReal |C t - C θ|
      rw [← ENNReal.ofReal_add (hC0 θ) (abs_nonneg (C t - C θ))]
      exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (C t - C θ)])
    _ = ENNReal.ofReal (C θ) + ∫⁻ t, ENNReal.ofReal |C t - C θ| ∂(μ n θ : Measure T) := by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal (C θ) + ENNReal.ofReal e := add_le_add le_rfl (hn θ)
    _ = _ := (ENNReal.ofReal_add (hC0 θ) he.le).symm
end FormalDP
end

end

section

/-! Transfer of bounded risks between actual dominated experiments. This is the
comparison step toward the sampling endpoint of `thm:local-minimax`; it does not
assert that a comparison experiment or a sampling minimax lower bound exists. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
namespace FormalDP
variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]

/-- A common bounded real test has expectations differing by at most twice
its absolute bound times probability TV. The test may depend on a decision rule. -/
theorem abs_integral_sub_le_probabilityTV {μ : Measure X} (f k : X → ℝ≥0)
    (hf : AEMeasurable f μ) (hk : AEMeasurable k μ)
    [IsProbabilityMeasure (μ.withDensity fun x => f x)]
    [IsProbabilityMeasure (μ.withDensity fun x => k x)]
    (g : X → ℝ) (hg : Measurable g) (B : ℝ) (hgb : ∀ x, ‖g x‖ ≤ B) :
    |(∫ x, g x ∂μ.withDensity (fun x => f x)) -
      (∫ x, g x ∂μ.withDensity (fun x => k x))| ≤
      2 * B * (probabilityTV (μ.withDensity fun x => f x)
        (μ.withDensity fun x => k x)).toReal := by
  have hfi := probabilityDensity_integrable f hf
  have hki := probabilityDensity_integrable k hk
  have hfg := hfi.mul_bdd hg.aestronglyMeasurable (Eventually.of_forall hgb)
  have hkg := hki.mul_bdd hg.aestronglyMeasurable (Eventually.of_forall hgb)
  rw [integral_withDensity_eq_integral_smul₀ hf,
    integral_withDensity_eq_integral_smul₀ hk]
  simp only [NNReal.smul_def, smul_eq_mul]
  rw [← integral_sub hfg hkg, probabilityTV_withDensity_toReal f k hf hk]
  calc
    _ ≤ ∫ x, ‖(f x : ℝ) * g x - (k x : ℝ) * g x‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ x, B * ‖(f x : ℝ) - (k x : ℝ)‖ ∂μ := by
      apply integral_mono (hfg.sub hkg).norm ((hfi.sub hki).norm.const_mul B)
      intro x
      dsimp only [Pi.sub_apply]
      rw [← sub_mul, norm_mul]
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hgb x)
        (norm_nonneg ((f x : ℝ) - (k x : ℝ)))
    _ = _ := by rw [integral_const_mul, densityHalfL1]; ring

/-- Bounded nonnegative losses have risk difference at most B times the input
TV, for arbitrary probability laws. No density representation is required. -/
theorem mechanismRisk_sub_le_probabilityTV_of_laws {n : ℕ}
    (P Q : Measure (Dataset X n)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (K : Mechanism X Z n) (loss : Z → ℝ≥0∞) (hloss : Measurable loss)
    (B : ℝ≥0) (hB : ∀ z, loss z ≤ B) :
    |(mechanismRisk K P loss).toReal - (mechanismRisk K Q loss).toReal| ≤
      (B : ℝ) * (probabilityTV P Q).toReal := by
  let g : Dataset X n → ℝ≥0∞ := fun S => ∫⁻ z, loss z ∂K.kernel S
  have hg : Measurable g := measurable_conditionalRisk K loss hloss
  have hgb : ∀ S, g S ≤ B := by
    intro S
    calc
      _ ≤ ∫⁻ _ : Z, (B : ℝ≥0∞) ∂K.kernel S := lintegral_mono hB
      _ = _ := by simp
  have hgf : ∀ S, g S < ∞ := fun S => (hgb S).trans_lt ENNReal.coe_lt_top
  have he (P : Measure (Dataset X n)) :
      (mechanismRisk K P loss).toReal = ∫ S, (g S).toReal ∂P :=
    (integral_toReal hg.aemeasurable (Eventually.of_forall hgf)).symm
  have hgr : ∀ S, (g S).toReal ≤ (B : ℝ) := fun S => by
    exact_mod_cast ENNReal.toReal_mono ENNReal.coe_ne_top (hgb S)
  have hPQ := integral_sub_le_probabilityTV_of_bounds P Q (fun S => (g S).toReal)
    hg.ennreal_toReal 0 B (fun _ => ENNReal.toReal_nonneg) hgr
  have hQP := integral_sub_le_probabilityTV_of_bounds Q P (fun S => (g S).toReal)
    hg.ennreal_toReal 0 B (fun _ => ENNReal.toReal_nonneg) hgr
  rw [probabilityTV_symm] at hQP
  rw [he, he, abs_le]
  constructor <;> linarith

namespace CentralDQMDensityModel
variable {μ : Measure X} {p : ℕ} {U : Set (E p)}
  (M N : CentralDQMDensityModel μ U)

/-- A common center and close DQM tangents yield a quantitative comparison
uniform over the local parameter, randomized mechanism and bounded loss. -/
theorem iid_mechanismRisk_eventually_close_of_commonCenter (hcenter : N.center = M.center)
    (hroot : M.sqrtDensityMap M.center = N.sqrtDensityMap M.center)
    (R : ℝ) (hR : 0 ≤ R) (B : ℝ≥0) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ θ : U,
      ‖θ.val - M.center‖ ≤ R / Real.sqrt (n : ℝ) →
      ∀ (K : Mechanism X Z n) (loss : Z → ℝ≥0∞), Measurable loss →
      (∀ z, loss z ≤ B) →
      |(mechanismRisk K (iidLaw (μ.withDensity fun x => M.density θ.val x) n) loss).toReal -
        (mechanismRisk K (iidLaw (μ.withDensity fun x => N.density θ.val x) n) loss).toReal| ≤
          2 * (B : ℝ) * (‖M.derivative - N.derivative‖ * R) + ε := by
  have hden : 0 < 2 * (B : ℝ) + 1 := by positivity
  have hc : 0 < ε / (2 * (B : ℝ) + 1) := div_pos hε hden
  filter_upwards [M.iid_probabilityTV_eventually_le_of_commonCenter N hcenter hroot
    R hR _ hc] with n hn
  intro θ hθ K loss hloss hlossB
  have hb := mechanismRisk_sub_le_probabilityTV_of_laws
    (iidLaw (μ.withDensity fun x => M.density θ.val x) n)
    (iidLaw (μ.withDensity fun x => N.density θ.val x) n) K loss hloss B hlossB
  apply hb.trans
  apply le_trans (show (B : ℝ) * _ ≤ 2 * (B : ℝ) * _ from
    mul_le_mul_of_nonneg_right (by nlinarith [B.coe_nonneg]) ENNReal.toReal_nonneg)
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hn θ hθ)
  rw [ENNReal.toReal_ofReal (add_nonneg (mul_nonneg (norm_nonneg _) hR) hc.le)] at ht
  have he : 2 * (B : ℝ) * (ε / (2 * (B : ℝ) + 1)) ≤ ε := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hden).mpr
    nlinarith
  calc
    _ ≤ 2 * (B : ℝ) * (‖M.derivative - N.derivative‖ * R +
        ε / (2 * (B : ℝ) + 1)) := mul_le_mul_of_nonneg_left ht (by positivity)
    _ ≤ _ := by nlinarith

/-- Same-tangent DQM experiments have asymptotically identical bounded risks,
uniformly in the root-n local parameter, randomized mechanism and bounded loss.
In particular the decision rule is allowed to vary with n and with the parameter
in this comparison; minimax arguments may subsequently restrict that class. -/
theorem iid_mechanismRisk_eventually_close_of_sameTangent (hcenter : N.center = M.center)
    (hroot : M.sqrtDensityMap M.center = N.sqrtDensityMap M.center)
    (hder : M.derivative = N.derivative)
    (R : ℝ) (hR : 0 ≤ R) (B : ℝ≥0) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ θ : U,
      ‖θ.val - M.center‖ ≤ R / Real.sqrt (n : ℝ) →
      ∀ (K : Mechanism X Z n) (loss : Z → ℝ≥0∞), Measurable loss →
      (∀ z, loss z ≤ B) →
      |(mechanismRisk K (iidLaw (μ.withDensity fun x => M.density θ.val x) n) loss).toReal -
        (mechanismRisk K (iidLaw (μ.withDensity fun x => N.density θ.val x) n) loss).toReal| ≤ ε := by
  simpa only [hder, sub_self, norm_zero, zero_mul, mul_zero, zero_add] using
    M.iid_mechanismRisk_eventually_close_of_commonCenter (Z := Z) N hcenter hroot R hR B ε hε

end CentralDQMDensityModel

namespace DQMDensityModel
variable {μ : Measure X} {p : ℕ} {U : Set (E p)}
  (M N : DQMDensityModel μ U)

/-- A common center and close DQM tangents yield a quantitative comparison
uniform over the local parameter, randomized mechanism and bounded loss. -/
theorem iid_mechanismRisk_eventually_close_of_commonCenter (θ₀ : U)
    (hroot : M.sqrtDensityMap θ₀.val = N.sqrtDensityMap θ₀.val)
    (R : ℝ) (hR : 0 ≤ R) (B : ℝ≥0) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ θ : U,
      ‖θ.val - θ₀.val‖ ≤ R / Real.sqrt (n : ℝ) →
      ∀ (K : Mechanism X Z n) (loss : Z → ℝ≥0∞), Measurable loss →
      (∀ z, loss z ≤ B) →
      |(mechanismRisk K (iidLaw (μ.withDensity fun x => M.density θ.val x) n) loss).toReal -
        (mechanismRisk K (iidLaw (μ.withDensity fun x => N.density θ.val x) n) loss).toReal| ≤
          2 * (B : ℝ) * (‖M.derivative θ₀ - N.derivative θ₀‖ * R) + ε := by
  exact (M.toCentralDQM θ₀).iid_mechanismRisk_eventually_close_of_commonCenter
    (N.toCentralDQM θ₀) rfl hroot R hR B ε hε

/-- Same-tangent DQM experiments have asymptotically identical bounded risks,
uniformly in the root-n local parameter, randomized mechanism and bounded loss.
In particular the decision rule is allowed to vary with n and with the parameter
in this comparison; minimax arguments may subsequently restrict that class. -/
theorem iid_mechanismRisk_eventually_close_of_sameTangent (θ₀ : U)
    (hroot : M.sqrtDensityMap θ₀.val = N.sqrtDensityMap θ₀.val)
    (hder : M.derivative θ₀ = N.derivative θ₀)
    (R : ℝ) (hR : 0 ≤ R) (B : ℝ≥0) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ θ : U,
      ‖θ.val - θ₀.val‖ ≤ R / Real.sqrt (n : ℝ) →
      ∀ (K : Mechanism X Z n) (loss : Z → ℝ≥0∞), Measurable loss →
      (∀ z, loss z ≤ B) →
      |(mechanismRisk K (iidLaw (μ.withDensity fun x => M.density θ.val x) n) loss).toReal -
        (mechanismRisk K (iidLaw (μ.withDensity fun x => N.density θ.val x) n) loss).toReal| ≤ ε := by
  exact (M.toCentralDQM θ₀).iid_mechanismRisk_eventually_close_of_sameTangent
    (N.toCentralDQM θ₀) rfl hroot hder R hR B ε hε

end DQMDensityModel
end FormalDP
end

end

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
namespace FormalDP

/-! Scalar normalized readouts for local experiment risk transfer. -/

def scalarCenteredReadout (p σ : ℝ) (z : E 1) : Fin 1 → ℝ :=
  fun _ => σ⁻¹ * (z 0 - p)

lemma scalarCenteredReadout_measurable (p σ : ℝ) : Measurable (scalarCenteredReadout p σ) := by
  unfold scalarCenteredReadout
  fun_prop

theorem scalarCenteredReadout_squaredLoss (p σ h : ℝ) (hσ : σ ≠ 0) (z : E 1) :
    ENNReal.ofReal (‖scalarCenteredReadout p σ z - (fun _ : Fin 1 => h)‖ ^ 2) =
      ENNReal.ofReal (σ⁻¹ ^ 2) *
        quadraticLoss (ContinuousLinearMap.id ℝ (E 1)) (scalarE1 (p + σ * h)) z := by
  have hq : quadraticLoss (ContinuousLinearMap.id ℝ (E 1)) (scalarE1 (p + σ * h)) z =
      ENNReal.ofReal ((z 0 - (p + σ * h))^2) := by
    simp [quadraticLoss, EuclideanSpace.norm_sq_eq, scalarE1, EuclideanSpace.basisFun_apply]
  rw [hq, ← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  change ‖fun _ : Fin 1 => σ⁻¹ * (z 0 - p) - h‖ ^ 2 = _
  rw [pi_norm_const, Real.norm_eq_abs, sq_abs]
  field_simp
  ring

theorem scalarCenteredReadout_squaredRisk (p σ h : ℝ) (hσ : σ ≠ 0)
    (μ : Measure (E 1)) :
    (∫⁻ z, ENNReal.ofReal (‖z - (fun _ : Fin 1 => h)‖ ^ 2)
      ∂μ.map (scalarCenteredReadout p σ)) =
      ENNReal.ofReal (σ⁻¹ ^ 2) *
        ∫⁻ z, quadraticLoss (ContinuousLinearMap.id ℝ (E 1)) (scalarE1 (p + σ * h)) z ∂μ := by
  rw [lintegral_map (by fun_prop) (scalarCenteredReadout_measurable p σ)]
  simp_rw [scalarCenteredReadout_squaredLoss p σ h hσ]
  exact lintegral_const_mul _ (measurable_quadraticLoss _ _)

theorem scalarCenteredReadout_iidSquaredRisk
    {X : Type*} [MeasurableSpace X] {n : ℕ}
    (M : EstimatorKernel X n 1) (P : Measure X)
    (p σ h : ℝ) (hσ : σ ≠ 0) :
    (∫⁻ z, ENNReal.ofReal (‖z - (fun _ : Fin 1 => h)‖ ^ 2)
      ∂iidOutputLaw (M.postprocess (scalarCenteredReadout p σ)
        (scalarCenteredReadout_measurable p σ)) P) =
      ENNReal.ofReal (σ⁻¹ ^ 2) *
        quadraticRisk M (iidLaw P n) (ContinuousLinearMap.id ℝ (E 1))
          (scalarE1 (p + σ * h)) := by
  rw [iidOutputLaw_postprocess_lintegral M P _
    (scalarCenteredReadout_measurable p σ) _ (by fun_prop)]
  simp_rw [scalarCenteredReadout_squaredLoss p σ h hσ]
  rw [lintegral_const_mul _ (measurable_quadraticLoss _ _)]
  congr 1
  exact (mechanismRisk_iidOutputLaw M P _ (measurable_quadraticLoss _ _)).symm
end FormalDP
end

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal RealInnerProductSpace Topology
namespace FormalDP
variable {d : ℕ}

/-- Center and scale a vector estimate before taking a compact output limit. -/
def centeredScaledReadout (a : E d) (c : ℝ) (z : E d) : E d := c • (z - a)

lemma centeredScaledReadout_measurable (a : E d) (c : ℝ) :
    Measurable (centeredScaledReadout a c) := by
  unfold centeredScaledReadout
  fun_prop

/-- Centering both estimate and target preserves the quadratic loss exactly,
including zero scale and singular loss operators. -/
theorem centeredScaledReadout_quadraticLoss (a θ z : E d) (c : ℝ)
    (W : E d →L[ℝ] E d) :
    quadraticLoss W (centeredScaledReadout a c θ) (centeredScaledReadout a c z) =
      ENNReal.ofReal (c ^ 2) * quadraticLoss W θ z := by
  have hsub : centeredScaledReadout a c z - centeredScaledReadout a c θ =
      c • (z - θ) := by
    unfold centeredScaledReadout
    rw [← smul_sub]
    congr 1
    abel
  unfold quadraticLoss
  rw [hsub, map_smul, real_inner_smul_left, real_inner_smul_right]
  rw [← ENNReal.ofReal_mul (sq_nonneg c)]
  congr 1
  ring

/-- The exact normalized risk identity uses the same actual iid mechanism;
no finite-risk or moment hypothesis is needed. -/
theorem centeredScaledReadout_iidQuadraticRisk
    {X : Type*} [MeasurableSpace X] {n : ℕ}
    (M : EstimatorKernel X n d) (P : Measure X)
    (a θ : E d) (c : ℝ) (W : E d →L[ℝ] E d) :
    (∫⁻ z, quadraticLoss W (centeredScaledReadout a c θ) z
      ∂iidOutputLaw (M.postprocess (centeredScaledReadout a c)
        (centeredScaledReadout_measurable a c)) P) =
      ENNReal.ofReal (c ^ 2) * quadraticRisk M (iidLaw P n) W θ := by
  rw [iidOutputLaw_postprocess_lintegral M P _
    (centeredScaledReadout_measurable a c) _ (measurable_quadraticLoss _ _)]
  simp_rw [centeredScaledReadout_quadraticLoss]
  rw [lintegral_const_mul _ (measurable_quadraticLoss _ _)]
  congr 1
  exact (mechanismRisk_iidOutputLaw M P _ (measurable_quadraticLoss _ _)).symm
/-- Differentiability at the center identifies the moving normalized target
on the privacy scale, without a neighborhood differentiability assumption. -/
theorem centeredScaledReadout_target_tendsto {p : ℕ}
    (ψ : E p → E d) (J : E p →L[ℝ] E d) (θ₀ h : E p)
    (hψ : HasFDerivAt ψ J θ₀) (τ : ℕ → ℝ)
    (hτ : Tendsto τ atTop atTop) :
    Tendsto (fun n => centeredScaledReadout (ψ θ₀) (τ n)
      (ψ (θ₀ + (τ n)⁻¹ • h))) atTop (𝓝 (J h)) := by
  have hp : HasDerivAt (fun t : ℝ => θ₀ + t • h) h 0 := by
    convert! (hasDerivAt_const (0 : ℝ) θ₀).add
      ((hasDerivAt_id (0 : ℝ)).smul_const h) using 1
    simp
  have hd : HasDerivAt (fun t : ℝ => ψ (θ₀ + t • h)) (J h) 0 := by
    exact (by simpa using hψ : HasFDerivAt ψ J (θ₀ + (0 : ℝ) • h)).comp_hasDerivAt 0 hp
  have hinv : Tendsto (fun n => (τ n)⁻¹) atTop (𝓝[≠] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_inv_atTop_zero.comp hτ, ?_⟩
    filter_upwards [hτ.eventually (eventually_gt_atTop 0)] with n hn
    exact inv_ne_zero hn.ne'
  simpa [centeredScaledReadout, Function.comp_def] using
    hd.tendsto_slope_zero.comp hinv

end FormalDP
