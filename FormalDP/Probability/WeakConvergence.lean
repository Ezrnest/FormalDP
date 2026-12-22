import FormalDP.Probability.TotalVariation
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import FormalDP.Analysis.Asymptotics

/-!
# Probability / WeakConvergence

Bounded Lipschitz tests quantify weak convergence under perturbations of random variables.
-/

section

/-! Quantitative bounded-Lipschitz control by the Lévy-Prokhorov distance. -/
noncomputable section
open MeasureTheory Filter Metric Set BoundedContinuousFunction
open scoped Topology ENNReal BoundedContinuousFunction
namespace FormalDP
variable {H : Type*} [PseudoMetricSpace H] [MeasurableSpace H] [OpensMeasurableSpace H]

/-- Nonnegative Lipschitz tests admit a uniform quantitative Prokhorov bound. -/
theorem nonneg_lipschitz_integral_le_of_prokhorov
    (P Q : ProbabilityMeasure H) (f : H →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x)
    (hlip : LipschitzWith 1 f) {ε : ℝ} (hε : 0 < ε)
    (hPQ : levyProkhorovEDist (P : Measure H) Q < ENNReal.ofReal ε) :
    (∫ x, f x ∂P) ≤ (∫ x, f x ∂Q) + ε * (1 + ‖f‖) := by
  let g : H →ᵇ ℝ := f + BoundedContinuousFunction.const H ε
  have hg (x : H) : g x = f x + ε := rfl
  have hbound (x : H) : g x ≤ ‖f‖ + ε := by rw [hg]; exact add_le_add_left (f.apply_le_norm x) ε
  have hgn (x : H) : 0 ≤ g x := by rw [hg]; linarith [hf x]
  have hsub (t : ℝ) : thickening ε {x | t ≤ f x} ⊆ {x | t ≤ g x} := by
    intro x hx
    obtain ⟨z, hz, hxz⟩ := mem_thickening_iff.mp hx
    have hd := hlip.dist_le_mul x z
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hd
    have hzx := (abs_le.mp hd).1
    change t ≤ f x + ε
    dsimp at hz
    linarith
  have hi (b : ℝ) : IntegrableOn (fun t => (Q : Measure H).real {x | t ≤ g x}) (Ioc 0 b) := by
    apply Measure.integrableOn_of_bounded (M := 1) measure_Ioc_lt_top.ne
    · have ha : Antitone (fun t : ℝ => (Q : Measure H) {x | t ≤ g x}) :=
        fun _ _ hst => measure_mono (fun _ hx => hst.trans hx)
      exact ha.measurable.ennreal_toReal.aestronglyMeasurable
    · filter_upwards [] with t
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      simp
  have hit : IntegrableOn (fun t => (Q : Measure H).real (thickening ε {x | t ≤ f x})) (Ioc 0 ‖f‖) := by
    apply Measure.integrableOn_of_bounded (M := 1) measure_Ioc_lt_top.ne
    · have ha : Antitone (fun t : ℝ => (Q : Measure H) (thickening ε {x | t ≤ f x})) :=
        fun _ _ hst => measure_mono (thickening_subset_of_subset ε (fun _ hx => hst.trans hx))
      exact ha.measurable.ennreal_toReal.aestronglyMeasurable
    · filter_upwards [] with t
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      simp
  have hcake := (g.integrable (Q : Measure H)).integral_eq_integral_Ioc_meas_le
    (Eventually.of_forall hgn) (Eventually.of_forall hbound)
  have hmono : (∫ t in Ioc 0 ‖f‖, (Q : Measure H).real (thickening ε {x | t ≤ f x})) ≤ ∫ x, g x ∂Q := by
    rw [hcake]
    apply (setIntegral_mono hit (hi ‖f‖) (fun t => measureReal_mono (hsub t))).trans
    apply setIntegral_mono_set (hi (‖f‖ + ε)) (Eventually.of_forall fun _ => measureReal_nonneg)
    exact Eventually.of_forall fun _ ht => ⟨ht.1, by linarith [ht.2]⟩
  have hh := f.integral_le_of_levyProkhorovEDist_lt (P : Measure H) Q hε hPQ
    (Eventually.of_forall hf)
  have hgint : (∫ x, g x ∂Q) = (∫ x, f x ∂Q) + ε := by
    simp only [hg]
    rw [integral_add (f.integrable _) (integrable_const ε)]
    simp
  rw [hgint] at hmono
  linarith

/-- Tests for the bounded-Lipschitz distance, with each bound at most one. -/
def UnitBoundedLipschitz (H : Type*) [PseudoMetricSpace H] :=
  {f : H →ᵇ ℝ // ‖f‖ ≤ 1 ∧ LipschitzWith 1 f}

instance : Inhabited (UnitBoundedLipschitz H) :=
  ⟨⟨0, by simp, by apply LipschitzWith.of_dist_le_mul; intro x y; simp⟩⟩

/-- Supremum over all unit bounded Lipschitz tests. -/
def boundedLipschitzDist (P Q : ProbabilityMeasure H) : ℝ :=
  ⨆ f : UnitBoundedLipschitz H, |(∫ x, f.val x ∂P) - (∫ x, f.val x ∂Q)|

omit [OpensMeasurableSpace H] in
theorem unitBoundedLipschitz_integral_abs_le (P Q : ProbabilityMeasure H)
    (f : UnitBoundedLipschitz H) :
    |(∫ x, f.val x ∂P) - (∫ x, f.val x ∂Q)| ≤ 2 := by
  have hi (R : ProbabilityMeasure H) : |∫ x, f.val x ∂R| ≤ 1 := by
    have h := norm_integral_le_of_norm_le_const (μ := (R : Measure H))
      (Eventually.of_forall fun x => (f.val.norm_coe_le_norm x).trans f.property.1)
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using h
  have h := abs_sub_le (∫ x, f.val x ∂P) 0 (∫ x, f.val x ∂Q)
  simp only [sub_zero, zero_sub, abs_neg] at h
  linarith [hi P, hi Q]

omit [OpensMeasurableSpace H] in
theorem boundedLipschitzDist_nonneg (P Q : ProbabilityMeasure H) :
    0 ≤ boundedLipschitzDist P Q := by
  exact le_ciSup_of_le ⟨2, by rintro _ ⟨f, rfl⟩; exact unitBoundedLipschitz_integral_abs_le P Q f⟩
    (default : UnitBoundedLipschitz H) (abs_nonneg _)

omit [OpensMeasurableSpace H] in
theorem boundedLipschitzDist_le_two (P Q : ProbabilityMeasure H) :
    boundedLipschitzDist P Q ≤ 2 :=
  ciSup_le (unitBoundedLipschitz_integral_abs_le P Q)

/-- The signed-test estimate is uniform over the entire unit test class. -/
theorem unitBoundedLipschitz_integral_le_of_prokhorov
    (P Q : ProbabilityMeasure H) (f : UnitBoundedLipschitz H)
    {ε : ℝ} (hε : 0 < ε)
    (hPQ : levyProkhorovEDist (P : Measure H) Q < ENNReal.ofReal ε) :
    (∫ x, f.val x ∂P) - (∫ x, f.val x ∂Q) ≤ 3 * ε := by
  let g : H →ᵇ ℝ := f.val + BoundedContinuousFunction.const H 1
  have hg (x : H) : g x = f.val x + 1 := rfl
  have hgn (x : H) : 0 ≤ g x := by
    have hx := (abs_le.mp (show |f.val x| ≤ 1 from (f.val.norm_coe_le_norm x).trans f.property.1)).1
    rw [hg]; linarith
  have hgl : LipschitzWith 1 g := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [hg, dist_add_right] using f.property.2.dist_le_mul x y
  have hgb : ‖g‖ ≤ 2 := by
    apply (norm_add_le _ _).trans
    have hc : ‖BoundedContinuousFunction.const H (1 : ℝ)‖ ≤ 1 := by
      apply BoundedContinuousFunction.norm_le (by norm_num) |>.mpr
      intro x; simp
    linarith [f.property.1]
  have h := nonneg_lipschitz_integral_le_of_prokhorov P Q g hgn hgl hε hPQ
  have he (R : ProbabilityMeasure H) : (∫ x, g x ∂R) = (∫ x, f.val x ∂R) + 1 := by
    simp only [hg]
    rw [integral_add (f.val.integrable _) (integrable_const 1)]
    simp
  rw [he, he] at h
  nlinarith

/-- A quantitative comparison with the Lévy-Prokhorov distance. -/
theorem boundedLipschitzDist_le_of_prokhorov
    (P Q : ProbabilityMeasure H) {ε : ℝ} (hε : 0 < ε)
    (hPQ : levyProkhorovEDist (P : Measure H) Q < ENNReal.ofReal ε) :
    boundedLipschitzDist P Q ≤ 3 * ε := by
  apply ciSup_le
  intro f
  apply abs_le.mpr
  constructor
  · have h := unitBoundedLipschitz_integral_le_of_prokhorov Q P f hε
      (by simpa only [levyProkhorovEDist_comm] using hPQ)
    linarith
  · exact unitBoundedLipschitz_integral_le_of_prokhorov P Q f hε hPQ

/-- Weak convergence on a separable metric space implies convergence in the
actual supremum over all unit bounded Lipschitz tests. -/
theorem boundedLipschitzDist_tendsto_zero [TopologicalSpace.SeparableSpace H]
    (P : ℕ → ProbabilityMeasure H) (Q : ProbabilityMeasure H)
    (hP : Tendsto P atTop (𝓝 Q)) :
    Tendsto (fun n => boundedLipschitzDist (P n) Q) atTop (𝓝 0) := by
  have hLP := (LevyProkhorov.continuous_ofMeasure_probabilityMeasure (Ω := H)).tendsto Q |>.comp hP
  have hd := tendsto_iff_dist_tendsto_zero.mp hLP
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hδ : 0 < ε / 4 := by positivity
  filter_upwards [hd.eventually (gt_mem_nhds hδ)] with n hn
  have he : levyProkhorovEDist (P n : Measure H) Q < ENNReal.ofReal (ε / 4) := by
    rw [← ENNReal.ofReal_toReal (levyProkhorovEDist_ne_top (P n : Measure H) Q)]
    exact (ENNReal.ofReal_lt_ofReal_iff hδ).mpr hn
  have hb := boundedLipschitzDist_le_of_prokhorov (P n) Q hδ he
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (boundedLipschitzDist_nonneg _ _)]
  linarith

omit [OpensMeasurableSpace H] in
/-- Every admissible test is bounded by the actual distance supremum. -/
theorem unitBoundedLipschitz_integral_le_dist (P Q : ProbabilityMeasure H)
    (f : UnitBoundedLipschitz H) :
    |(∫ x, f.val x ∂P) - (∫ x, f.val x ∂Q)| ≤ boundedLipschitzDist P Q := by
  have hb : BddAbove (Set.range (fun g : UnitBoundedLipschitz H =>
      |(∫ x, g.val x ∂P) - (∫ x, g.val x ∂Q)|)) :=
    ⟨2, by rintro _ ⟨g, rfl⟩; exact unitBoundedLipschitz_integral_abs_le P Q g⟩
  exact le_ciSup hb f

omit [OpensMeasurableSpace H] in
/-- The triangle inequality permits a moving Gaussian target in diagonal limits. -/
theorem boundedLipschitzDist_triangle (P Q R : ProbabilityMeasure H) :
    boundedLipschitzDist P R ≤ boundedLipschitzDist P Q + boundedLipschitzDist Q R := by
  apply ciSup_le
  intro f
  exact (abs_sub_le (∫ x, f.val x ∂P) (∫ x, f.val x ∂Q) (∫ x, f.val x ∂R)).trans
    (add_le_add (unitBoundedLipschitz_integral_le_dist P Q f)
      (unitBoundedLipschitz_integral_le_dist Q R f))

omit [OpensMeasurableSpace H] in
theorem boundedLipschitzDist_comm (P Q : ProbabilityMeasure H) :
    boundedLipschitzDist P Q = boundedLipschitzDist Q P := by
  simp only [boundedLipschitzDist, abs_sub_comm]

/-- Two sequences with the same weak limit approach each other uniformly
over the unit bounded-Lipschitz test class. -/
theorem boundedLipschitzDist_tendsto_zero_of_common_limit [TopologicalSpace.SeparableSpace H]
    (P Q : ℕ → ProbabilityMeasure H) (R : ProbabilityMeasure H)
    (hP : Tendsto P atTop (𝓝 R)) (hQ : Tendsto Q atTop (𝓝 R)) :
    Tendsto (fun n => boundedLipschitzDist (P n) (Q n)) atTop (𝓝 0) := by
  apply squeeze_zero (fun n => boundedLipschitzDist_nonneg _ _)
    (fun n => (boundedLipschitzDist_triangle (P n) R (Q n)).trans_eq
      (by rw [boundedLipschitzDist_comm R (Q n)]))
  simpa using (boundedLipschitzDist_tendsto_zero P R hP).add
    (boundedLipschitzDist_tendsto_zero Q R hQ)
end FormalDP
end

end

section

/-! Mean-square perturbations under varying probability laws. Quantitative
Lipschitz-test bounds transfer weak convergence without a fixed sample space. -/
noncomputable section
open MeasureTheory Filter BoundedContinuousFunction
open scoped Topology ENNReal NNReal BoundedContinuousFunction
namespace FormalDP
variable {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [MeasurableSpace H] [BorelSpace H]

omit [NormedSpace ℝ H] [MeasurableSpace H] [BorelSpace H] in
/-- Cauchy--Schwarz for the norm of a random vector under a probability law. -/
theorem integral_norm_le_sqrt_second_moment (ν : Measure Ω) [IsProbabilityMeasure ν]
    (f : Ω → H) (hf : MemLp f 2 ν) :
    (∫ x, ‖f x‖ ∂ν) ≤ Real.sqrt (∫ x, ‖f x‖^2 ∂ν) := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall fun x => norm_nonneg (f x))
    (Eventually.of_forall fun _ : Ω => (zero_le_one : (0 : ℝ) ≤ 1))
    (by simpa using hf.norm) (by simpa using (memLp_const (1 : ℝ) : MemLp (fun _ : Ω => (1 : ℝ)) 2 ν))
  simpa only [mul_one, Real.rpow_two, one_pow, integral_const, probReal_univ, smul_eq_mul,
    Real.one_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_one] using h

omit [NormedSpace ℝ H] in
/-- A Lipschitz test distinguishes two coupled laws by at most their root
mean-square distance times its Lipschitz constant. -/
theorem lipschitz_integral_sub_le_meanSquare (ν : Measure Ω) [IsProbabilityMeasure ν]
    (f g : Ω → H) (hf : Measurable f) (hg : Measurable g)
    (hd : MemLp (fun x => f x - g x) 2 ν)
    (F : H →ᵇ ℝ) {L : ℝ≥0} (hF : LipschitzWith L F) :
    |(∫ x, F (f x) ∂ν) - (∫ x, F (g x) ∂ν)| ≤
      (L : ℝ) * Real.sqrt (∫ x, ‖f x - g x‖^2 ∂ν) := by
  have hfi : Integrable (fun x => F (f x)) ν := Integrable.of_bound
    (F.continuous.measurable.comp hf).aestronglyMeasurable ‖F‖
    (Eventually.of_forall fun x => F.norm_coe_le_norm (f x))
  have hgi : Integrable (fun x => F (g x)) ν := Integrable.of_bound
    (F.continuous.measurable.comp hg).aestronglyMeasurable ‖F‖
    (Eventually.of_forall fun x => F.norm_coe_le_norm (g x))
  rw [← integral_sub hfi hgi, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ x, ‖F (f x) - F (g x)‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ ∫ x, (L : ℝ) * ‖f x - g x‖ ∂ν := by
      apply integral_mono (hfi.sub hgi).norm ((hd.integrable (by norm_num)).norm.const_mul L)
      intro x
      exact hF.norm_sub_le (f x) (g x)
    _ = (L : ℝ) * ∫ x, ‖f x - g x‖ ∂ν := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (integral_norm_le_sqrt_second_moment ν _ hd) L.coe_nonneg

omit [NormedSpace ℝ H] in
/-- Weak convergence is preserved by a mean-square perturbation under arbitrary
varying probability laws. Only the difference needs a finite second moment. -/
theorem probabilityLaw_tendsto_of_meanSquare
    (ν : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (ν n)]
    (f g : ℕ → Ω → H) (hf : ∀ n, Measurable (f n)) (hg : ∀ n, Measurable (g n))
    (hd : ∀ n, MemLp (fun x => f n x - g n x) 2 (ν n))
    (P : ProbabilityMeasure H)
    (hlim : Tendsto (β := ProbabilityMeasure H) (fun n => (⟨(ν n).map (g n), Measure.isProbabilityMeasure_map (hg n).aemeasurable⟩ :
      ProbabilityMeasure H)) atTop (𝓝 P))
    (hrem : Tendsto (fun n => ∫ x, ‖f n x - g n x‖^2 ∂ν n) atTop (𝓝 0)) :
    Tendsto (β := ProbabilityMeasure H) (fun n => (⟨(ν n).map (f n), Measure.isProbabilityMeasure_map (hf n).aemeasurable⟩ :
      ProbabilityMeasure H)) atTop (𝓝 P) := by
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  intro F hbounded hlip
  obtain ⟨L, hL⟩ := hlip
  let G : H →ᵇ ℝ := { toFun := F, continuous_toFun := hL.continuous, map_bounded' := hbounded }
  have ht := tendsto_iff_forall_lipschitz_integral_tendsto.mp hlim F hbounded ⟨L, hL⟩
  change Tendsto (fun n => ∫ x, F x ∂(ν n).map (f n)) atTop (𝓝 (∫ x, F x ∂P))
  change Tendsto (fun n => ∫ x, F x ∂(ν n).map (g n)) atTop (𝓝 (∫ x, F x ∂P)) at ht
  have herr : Tendsto (fun n => (∫ x, F (f n x) ∂ν n) - (∫ x, F (g n x) ∂ν n)) atTop (𝓝 0) := by
    apply squeeze_zero_norm
    · intro n
      exact lipschitz_integral_sub_le_meanSquare (ν n) (f n) (g n) (hf n) (hg n) (hd n) G hL
    · simpa using hrem.sqrt.const_mul (L : ℝ)
  have he (n : ℕ) : (∫ x, F x ∂(ν n).map (g n)) = ∫ x, F (g n x) ∂ν n :=
    integral_map (hg n).aemeasurable hL.continuous.aestronglyMeasurable
  have he' (n : ℕ) : (∫ x, F x ∂(ν n).map (f n)) = ∫ x, F (f n x) ∂ν n :=
    integral_map (hf n).aemeasurable hL.continuous.aestronglyMeasurable
  simp only [he] at ht
  simpa only [he', sub_add_cancel, zero_add] using herr.add ht
end FormalDP
end

end

section

/-! One deterministic precision index for simultaneous risk and distribution
errors, including a convergent sequence of Gaussian target laws. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace FormalDP
variable {Θ H : Type*} [PseudoMetricSpace H] [MeasurableSpace H] [OpensMeasurableSpace H]

omit [OpensMeasurableSpace H] in
/-- Two candidate-wise uniform approximations admit the same slow diagonal.
Neither the index nor the thresholds depend on observations or true parameters. -/
theorem exists_joint_uniform_diagonal
    (T : ℕ → Set Θ) (r : ℕ → ℕ → Θ → ℝ)
    (L : ℕ → ℕ → Θ → ProbabilityMeasure H)
    (c : ℕ → ℝ) (C : ℝ) (Q : ℕ → ProbabilityMeasure H) (P : ProbabilityMeasure H)
    (hr : ∀ k ε, 0 < ε → ∀ᶠ n in atTop, ∀ θ ∈ T n, |r k n θ - c k| < ε)
    (hL : ∀ k ε, 0 < ε → ∀ᶠ n in atTop, ∀ θ ∈ T n,
      boundedLipschitzDist (L k n θ) (Q k) < ε)
    (hc : Tendsto c atTop (𝓝 C))
    (hQ : Tendsto (fun k => boundedLipschitzDist (Q k) P) atTop (𝓝 0)) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
      (∀ ε, 0 < ε → ∀ᶠ n in atTop, ∀ θ ∈ T n, |r (k n) n θ - C| < ε) ∧
      (∀ ε, 0 < ε → ∀ᶠ n in atTop, ∀ θ ∈ T n,
        boundedLipschitzDist (L (k n) n θ) P < ε) := by
  let e := fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)
  have he (k : ℕ) : 0 < e k := by dsimp [e]; positivity
  obtain ⟨k, hk, hgood⟩ := exists_eventual_diagonal
    (fun k n => ∀ θ ∈ T n, |r k n θ - c k| < e k ∧
      boundedLipschitzDist (L k n θ) (Q k) < e k) (by
        intro k
        filter_upwards [hr k (e k) (he k), hL k (e k) (he k)] with n hn hm θ hθ
        exact ⟨hn θ hθ, hm θ hθ⟩)
  have helim : Tendsto (fun n => e (k n)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hk
  have hclim : Tendsto (fun n => |c (k n) - C|) atTop (𝓝 0) := by
    simpa using ((hc.comp hk).sub_const C).abs
  have hrlim := helim.add hclim
  have hdlim := helim.add (hQ.comp hk)
  simp only [zero_add, Function.comp_def] at hrlim hdlim
  refine ⟨k, hk, ?_, ?_⟩
  · intro ε hε
    filter_upwards [hgood, hrlim.eventually (gt_mem_nhds hε)] with n hn he θ hθ
    have h := (abs_sub_le (r (k n) n θ) (c (k n)) C)
    linarith [(hn θ hθ).1]
  · intro ε hε
    filter_upwards [hgood, hdlim.eventually (gt_mem_nhds hε)] with n hn he θ hθ
    have h := boundedLipschitzDist_triangle (L (k n) n θ) (Q (k n)) P
    linarith [(hn θ hθ).2]
end FormalDP
end

end

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace FormalDP
/-- Scheffe's density argument: equal unit masses and almost-everywhere
convergence imply convergence in L1, without a common dominating density. -/
theorem integral_abs_sub_tendsto_zero_of_density_ae
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : ℕ → Ω → ℝ) (g : Ω → ℝ)
    (hf : ∀ n, Integrable (f n) μ) (hg : Integrable g μ)
    (hf0 : ∀ n, ∀ᵐ x ∂μ, 0 ≤ f n x) (hg0 : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hfmass : ∀ n, ∫ x, f n x ∂μ = 1) (hgmass : ∫ x, g x ∂μ = 1)
    (hfg : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => ∫ x, |f n x - g x| ∂μ) atTop (𝓝 0) := by
  have hmin (n : ℕ) : Integrable (fun x => min (f n x) (g x)) μ := (hf n).inf hg
  have hminlim : Tendsto (fun n => ∫ x, min (f n x) (g x) ∂μ)
      atTop (𝓝 (∫ x, g x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence g
    · intro n
      exact (hmin n).aestronglyMeasurable
    · exact hg
    · intro n
      filter_upwards [hf0 n, hg0] with x hfx hgx
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min hfx hgx)]
      exact min_le_right _ _
    · filter_upwards [hfg] with x hx
      simpa using hx.min (tendsto_const_nhds : Tendsto (fun _ : ℕ => g x) atTop (𝓝 (g x)))
  rw [hgmass] at hminlim
  have he (n : ℕ) : (∫ x, |f n x - g x| ∂μ) =
      2 - 2 * ∫ x, min (f n x) (g x) ∂μ := by
    have hpoint (x : Ω) : |f n x - g x| = f n x + g x - 2 * min (f n x) (g x) := by
      by_cases h : f n x ≤ g x
      · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
        ring
      · rw [min_eq_right (le_of_not_ge h), abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]
        ring
    simp_rw [hpoint]
    rw [integral_sub (show Integrable (fun x => f n x + g x) μ from (hf n).add hg) ((hmin n).const_mul 2),
      integral_add (hf n) hg, integral_const_mul, hfmass, hgmass]
    norm_num
  simp_rw [he]
  simpa using ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2)).sub (hminlim.const_mul 2))

private theorem density_integral_bounded_test
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (h : Ω → ℝ) (hh : Integrable h μ)
    (h0 : ∀ᵐ x ∂μ, 0 ≤ h x) (F : Ω → ℝ) :
    (∫ x, F x ∂μ.withDensity (fun x => ENNReal.ofReal (h x))) =
      ∫ x, h x * F x ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul₀
    hh.aemeasurable.ennreal_ofReal
    (Eventually.of_forall (fun x => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards [h0] with x hx
  simp [ENNReal.toReal_ofReal hx, smul_eq_mul]

/-- Probability measures represented by nonnegative unit-mass densities converge
when their densities converge almost everywhere.  The proof uses Scheffe's
`L¹` conclusion and the bounded-continuous test characterization of the
probability-measure topology. -/
theorem probabilityMeasure_tendsto_of_density_ae
    {Ω : Type*} [PseudoMetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (μ : Measure Ω)
    (f : ℕ → Ω → ℝ) (g : Ω → ℝ)
    (hf : ∀ n, Integrable (f n) μ) (hg : Integrable g μ)
    (hf0 : ∀ n, ∀ᵐ x ∂μ, 0 ≤ f n x)
    (hg0 : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hfmass : ∀ n, ∫ x, f n x ∂μ = 1)
    (hgmass : ∫ x, g x ∂μ = 1)
    (hfg : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (P : ℕ → ProbabilityMeasure Ω) (P_lim : ProbabilityMeasure Ω)
    (hP : ∀ n, (P n : Measure Ω) = μ.withDensity
      (fun x => ENNReal.ofReal (f n x)))
    (hP_lim : (P_lim : Measure Ω) = μ.withDensity
      (fun x => ENNReal.ofReal (g x))) :
    Tendsto (β := ProbabilityMeasure Ω) P atTop (𝓝 P_lim) := by
  have hL1 : Tendsto (fun n => ∫ x, |f n x - g x| ∂μ) atTop (𝓝 0) :=
    integral_abs_sub_tendsto_zero_of_density_ae μ f g hf hg hf0 hg0 hfmass hgmass hfg
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro F
  have hFbounded : ∀ x, |F x| ≤ ‖F‖ := fun x => F.norm_coe_le_norm x
  have htest (n : ℕ) :
      (∫ x, F x ∂(P n : Measure Ω)) = ∫ x, f n x * F x ∂μ := by
    rw [hP n, density_integral_bounded_test μ (f n) (hf n) (hf0 n) F]
  have htest_lim :
      (∫ x, F x ∂(P_lim : Measure Ω)) = ∫ x, g x * F x ∂μ := by
    rw [hP_lim, density_integral_bounded_test μ g hg hg0 F]
  rw [htest_lim]
  have herr : Tendsto (fun n => ∫ x, (f n x - g x) * F x ∂μ) atTop (𝓝 0) := by
    refine squeeze_zero_norm (f := fun n => ∫ x, (f n x - g x) * F x ∂μ)
      (a := fun n => ‖F‖ * ∫ x, |f n x - g x| ∂μ) ?_ ?_
    · intro n
      have hprod : Integrable (fun x => (f n x - g x) * F x) μ :=
        ((hf n).sub hg).mul_bdd F.continuous.aestronglyMeasurable
          (Eventually.of_forall hFbounded)
      calc
        ‖∫ x, (f n x - g x) * F x ∂μ‖ ≤
            ∫ x, ‖(f n x - g x) * F x‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ x, ‖F‖ * |f n x - g x| ∂μ := by
          have hdiffn : Integrable (fun x => ‖F‖ * |f n x - g x|) μ := by
            exact ((hf n).sub hg).norm.const_mul ‖F‖
          refine integral_mono hprod.norm hdiffn ?_
          intro x
          change ‖(f n x - g x) * F x‖ ≤ ‖F‖ * |f n x - g x|
          rw [norm_mul, Real.norm_eq_abs]
          calc
            |f n x - g x| * |F x| = |F x| * |f n x - g x| := by ring
            _ ≤ ‖F‖ * |f n x - g x| :=
              mul_le_mul_of_nonneg_right (hFbounded x) (abs_nonneg _)
        _ = ‖F‖ * ∫ x, |f n x - g x| ∂μ := integral_const_mul _ _
    · simpa using hL1.const_mul ‖F‖
  have hident (n : ℕ) :
      (∫ x, f n x * F x ∂μ) - ∫ x, g x * F x ∂μ =
      ∫ x, (f n x - g x) * F x ∂μ := by
    rw [← integral_sub]
    · apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun x => by ring)
    · exact ((hf n).mul_bdd F.continuous.aestronglyMeasurable
        (Eventually.of_forall hFbounded))
    · exact (hg.mul_bdd F.continuous.aestronglyMeasurable
        (Eventually.of_forall hFbounded))
  have hsubt : Tendsto
      (fun n => (∫ x, f n x * F x ∂μ) - ∫ x, g x * F x ∂μ)
      atTop (𝓝 0) := by
    apply herr.congr'
    exact Filter.Eventually.of_forall (fun n => (hident n).symm)
  have hsubtP0 : Tendsto
      (fun n => (∫ x, F x ∂(P n : Measure Ω)) - ∫ x, g x * F x ∂μ)
      atTop (𝓝 0) := by
    apply hsubt.congr'
    exact Filter.Eventually.of_forall (fun n => by
      change (∫ x, f n x * F x ∂μ) - ∫ x, g x * F x ∂μ =
        (∫ x, F x ∂(P n : Measure Ω)) - ∫ x, g x * F x ∂μ
      rw [htest n])
  have hsubtP : Tendsto
      (fun n => (∫ x, F x ∂(P n : Measure Ω)) - ∫ x, g x * F x ∂μ)
      atTop (𝓝 ((∫ x, g x * F x ∂μ) - ∫ x, g x * F x ∂μ)) := by
    simpa using hsubtP0
  exact (tendsto_sub_const_iff
    (f := fun n => ∫ x, F x ∂(P n : Measure Ω))
    (c := ∫ x, g x * F x ∂μ)
    (∫ x, g x * F x ∂μ)).mp hsubtP

end FormalDP

/-! Weak convergence is unchanged by a vanishing event-total-variation error,
including when both probability laws vary. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace FormalDP

/-- A varying probability law has the same weak limit as a TV-close law. -/
theorem probabilityMeasure_tendsto_of_varying_probabilityTV
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (P Q : ℕ → ProbabilityMeasure X) (μ : ProbabilityMeasure X)
    (hP : Tendsto P atTop (𝓝 μ))
    (hTV : Tendsto (fun n => probabilityTV (P n : Measure X) (Q n : Measure X))
      atTop (𝓝 0)) : Tendsto Q atTop (𝓝 μ) := by
  have hfin : ∀ n, probabilityTV (P n : Measure X) (Q n : Measure X) ≠ ∞ :=
    fun n => ne_top_of_le_ne_top ENNReal.one_ne_top (probabilityTV_le_one _ _)
  have ht : Tendsto (fun n => (probabilityTV (P n : Measure X)
      (Q n : Measure X)).toReal) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal_zero_iff hfin).mpr hTV
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have hp := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hP f
  apply hp.congr_dist
  have hb (n : ℕ) : |(∫ x, f x ∂(P n : Measure X)) - ∫ x, f x ∂(Q n : Measure X)| ≤
      (2 * ‖f‖) * (probabilityTV (P n : Measure X) (Q n : Measure X)).toReal := by
    have hbounds (x : X) : -‖f‖ ≤ f x ∧ f x ≤ ‖f‖ :=
      abs_le.mp (f.norm_coe_le_norm x)
    have h1 := integral_sub_le_probabilityTV_of_bounds (P n : Measure X) (Q n : Measure X)
      f f.continuous.measurable (-‖f‖) ‖f‖ (fun x => (hbounds x).1) (fun x => (hbounds x).2)
    have h2 := integral_sub_le_probabilityTV_of_bounds (Q n : Measure X) (P n : Measure X)
      f f.continuous.measurable (-‖f‖) ‖f‖ (fun x => (hbounds x).1) (fun x => (hbounds x).2)
    rw [probabilityTV_symm] at h2
    rw [abs_le]
    constructor <;> linarith
  have hz : Tendsto (fun n => (2 * ‖f‖) *
      (probabilityTV (P n : Measure X) (Q n : Measure X)).toReal) atTop (𝓝 0) := by
    simpa using ht.const_mul (2 * ‖f‖)
  simpa only [Real.dist_eq] using squeeze_zero (fun n => abs_nonneg _) hb hz

end FormalDP
