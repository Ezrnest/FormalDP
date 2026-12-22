import FormalDP.Probability.Kernels
import FormalDP.Probability.WeakConvergence
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.MeasurableLIntegral
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Weak convergence of kernel mixtures

Weakly converging input laws may be integrated against a changing uniformly
bounded Lipschitz family. This permits continuous extensions of count-lattice
test lifts; a finite-sample kernel need not itself be a continuum profile.
The fixed-input theorem integrates actual fiberwise weak limits, including
compactified actions, without assuming eventwise total-variation convergence.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Metric Set BoundedContinuousFunction
open scoped Topology ENNReal NNReal BoundedContinuousFunction
namespace FormalDP

/-- A weakly continuous family of Borel probability laws is a measurable
family of measures. This avoids imposing measurability on a chosen Gaussian
covariance factor when only its law is continuous. -/
theorem probabilityMeasure_measurable_of_continuous
    {T H : Type*} [TopologicalSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]
    [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H] [HasOuterApproxClosed H]
    (P : T → ProbabilityMeasure H) (hP : Continuous P) :
    Measurable (fun t => (P t : Measure H)) := by
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    BorelSpace.measurable_eq isPiSystem_isOpen
  intro s hs
  have hl : LowerSemicontinuous (fun t => (P t : Measure H) s) := by
    apply lowerSemicontinuous_iff_le_liminf.mpr
    intro t
    exact ProbabilityMeasure.le_liminf_measure_open_of_tendsto (hP.tendsto t) hs
  exact hl.measurable

/-- The actual Markov kernel associated with a weakly continuous family. -/
def continuousProbabilityKernel
    {T H : Type*} [TopologicalSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]
    [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H] [HasOuterApproxClosed H]
    (P : T → ProbabilityMeasure H) (hP : Continuous P) : Kernel T H where
  toFun t := P t
  measurable' := probabilityMeasure_measurable_of_continuous P hP

instance continuousProbabilityKernel_isMarkov
    {T H : Type*} [TopologicalSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]
    [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H] [HasOuterApproxClosed H]
    (P : T → ProbabilityMeasure H) (hP : Continuous P) :
    IsMarkovKernel (continuousProbabilityKernel P hP) where
  isProbabilityMeasure t := (P t).prop

@[simp] theorem continuousProbabilityKernel_apply
    {T H : Type*} [TopologicalSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]
    [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H] [HasOuterApproxClosed H]
    (P : T → ProbabilityMeasure H) (hP : Continuous P) (t : T) :
    continuousProbabilityKernel P hP t = (P t : Measure H) := rfl

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]

omit [OpensMeasurableSpace E] in
/-- Scale the unit-test bound to an arbitrary common norm/Lipschitz bound. -/
theorem boundedLipschitz_integral_sub_le
    (P Q : ProbabilityMeasure E) (f : E →ᵇ ℝ) (C : ℝ≥0)
    (hC : 0 < C) (hnorm : ‖f‖ ≤ C) (hlip : LipschitzWith C f) :
    |(∫ x, f x ∂(P : Measure E)) - ∫ x, f x ∂(Q : Measure E)| ≤
      (C : ℝ) * boundedLipschitzDist P Q := by
  let g : E →ᵇ ℝ := ((C : ℝ)⁻¹) • f
  have hCr : 0 < (C : ℝ) := hC
  have hgnorm : ‖g‖ ≤ 1 := by
    change ‖((C : ℝ)⁻¹) • f‖ ≤ 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hCr)]
    exact (inv_mul_le_iff₀ hCr).mpr (by simpa using hnorm)
  have hglip : LipschitzWith 1 g := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist ((C : ℝ)⁻¹ * f x) ((C : ℝ)⁻¹ * f y) ≤ _
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hCr)]
    have hxy := hlip.dist_le_mul x y
    rw [Real.dist_eq] at hxy
    simpa [hCr.ne', mul_assoc] using
      mul_le_mul_of_nonneg_left hxy (inv_nonneg.mpr hCr.le)
  have hunit := unitBoundedLipschitz_integral_le_dist P Q
    (⟨g, hgnorm, hglip⟩ : UnitBoundedLipschitz E)
  have heq (R : ProbabilityMeasure E) :
      (∫ x, g x ∂(R : Measure E)) = (C : ℝ)⁻¹ * ∫ x, f x ∂(R : Measure E) := by
    exact integral_const_mul _ _
  change |(∫ x, g x ∂(P : Measure E)) - ∫ x, g x ∂(Q : Measure E)| ≤ _ at hunit
  rw [heq P, heq Q, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hCr)] at hunit
  exact (inv_mul_le_iff₀ hCr).mp hunit

/-- Quantitative transport of the full unit test class by a Lipschitz map. -/
theorem boundedLipschitzDist_map_le
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (P Q : ProbabilityMeasure E) (g : E → Y) {C : ℝ≥0} (hg : LipschitzWith C g) :
    boundedLipschitzDist (P.map hg.continuous.measurable.aemeasurable)
      (Q.map hg.continuous.measurable.aemeasurable) ≤
        (max 1 C : ℝ≥0) * boundedLipschitzDist P Q := by
  apply ciSup_le
  intro f
  let F : E →ᵇ ℝ := f.val.compContinuous ⟨g, hg.continuous⟩
  have hnorm : ‖F‖ ≤ (max 1 C : ℝ≥0) :=
    ((BoundedContinuousFunction.norm_compContinuous_le _ _).trans f.property.1).trans
      (by exact_mod_cast (le_max_left (1 : ℝ≥0) C))
  have hlip : LipschitzWith (max 1 C) F := by
    have hi : LipschitzWith C F := by
      change LipschitzWith C (f.val ∘ g)
      simpa only [one_mul] using f.property.2.comp hg
    exact hi.weaken (le_max_right 1 C)
  change |(∫ z, f.val z ∂((P : Measure E).map g)) -
    ∫ z, f.val z ∂((Q : Measure E).map g)| ≤ _
  rw [integral_map hg.continuous.measurable.aemeasurable f.val.continuous.aestronglyMeasurable,
    integral_map hg.continuous.measurable.aemeasurable f.val.continuous.aestronglyMeasurable]
  exact boundedLipschitz_integral_sub_le P Q F (max 1 C)
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hnorm hlip

/-- A common Lipschitz readout preserves uniform bounded-Lipschitz
approximation, including when neither family has a parameterwise limit. -/
theorem boundedLipschitzDist_map_tendstoUniformlyOn
    {Y α : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {S : Set α} (P Q : ℕ → α → ProbabilityMeasure E)
    (g : E → Y) {C : ℝ≥0} (hg : LipschitzWith C g)
    (h : TendstoUniformlyOn (fun n x => boundedLipschitzDist (P n x) (Q n x))
      (fun _ => 0) atTop S) :
    TendstoUniformlyOn (fun n x => boundedLipschitzDist
      ((P n x).map hg.continuous.measurable.aemeasurable)
      ((Q n x).map hg.continuous.measurable.aemeasurable)) (fun _ => 0) atTop S := by
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  have hC : 0 < ((max 1 C : ℝ≥0) : ℝ) := by positivity
  intro e he
  filter_upwards [h (e / (max 1 C : ℝ≥0)) (div_pos he hC)] with n hn x hx
  have hi : boundedLipschitzDist (P n x) (Q n x) < e / (max 1 C : ℝ≥0) := by
    simpa only [Real.dist_eq, zero_sub, abs_neg,
      abs_of_nonneg (boundedLipschitzDist_nonneg _ _)] using hn x hx
  have hb := (boundedLipschitzDist_map_le (P n x) (Q n x) g hg).trans_lt
    (by simpa only [mul_comm] using (lt_div_iff₀ hC).mp hi)
  simpa only [Real.dist_eq, zero_sub, abs_neg,
    abs_of_nonneg (boundedLipschitzDist_nonneg _ _)] using hb

/-- Uniformly bounded Lipschitz lifts can vary with the weakly converging law.
Pointwise convergence is only required under the limiting input law. -/
theorem integral_tendsto_of_varying_boundedLipschitz [TopologicalSpace.SeparableSpace E]
    (P : ℕ → ProbabilityMeasure E) (Q : ProbabilityMeasure E)
    (hP : Tendsto P atTop (𝓝 Q))
    (f : ℕ → E →ᵇ ℝ) (g : E →ᵇ ℝ) (C : ℝ≥0) (hC : 0 < C)
    (hnorm : ∀ n, ‖f n‖ ≤ C) (hlip : ∀ n, LipschitzWith C (f n))
    (hpoint : ∀ᵐ x ∂(Q : Measure E), Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => ∫ x, f n x ∂(P n : Measure E)) atTop
      (𝓝 (∫ x, g x ∂(Q : Measure E))) := by
  have hdiff : Tendsto (fun n => (∫ x, f n x ∂(P n : Measure E)) -
      ∫ x, f n x ∂(Q : Measure E)) atTop (𝓝 0) := by
    apply squeeze_zero_norm
    · intro n
      exact boundedLipschitz_integral_sub_le (P n) Q (f n) C hC (hnorm n) (hlip n)
    · simpa using (boundedLipschitzDist_tendsto_zero P Q hP).const_mul (C : ℝ)
  have hfixed : Tendsto (fun n => ∫ x, f n x ∂(Q : Measure E)) atTop
      (𝓝 (∫ x, g x ∂(Q : Measure E))) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (C : ℝ))
    · intro n
      exact (f n).continuous.aestronglyMeasurable
    · exact integrable_const _
    · intro n
      exact Eventually.of_forall fun x => ((f n).norm_coe_le_norm x).trans (hnorm n)
    · exact hpoint
  simpa only [sub_add_cancel, zero_add] using hdiff.add hfixed

omit [MeasurableSpace E] [OpensMeasurableSpace E] in
/-- A bounded Lipschitz test on a lattice admits a global continuous extension
with the same Lipschitz constant and the same absolute bound. -/
theorem exists_boundedLipschitz_extension
    (S : Set E) (f : E → ℝ) (C : ℝ≥0) (B : ℝ) (hB : 0 ≤ B)
    (hlip : LipschitzOnWith C f S) (hbound : ∀ x ∈ S, |f x| ≤ B) :
    ∃ g : E →ᵇ ℝ, ‖g‖ ≤ B ∧ LipschitzWith C g ∧ EqOn f g S := by
  obtain ⟨g, hg, heq⟩ := hlip.extend_real
  let k : E → ℝ := fun x => max (-B) (min (g x) B)
  have hk : LipschitzWith C k := (hg.min_const B).const_max (-B)
  have hkb (x : E) : |k x| ≤ B := by
    apply abs_le.mpr
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  let G : E →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨k, hk.continuous⟩ (2 * B) (by
    intro x y
    rw [Real.dist_eq]
    change |k x - k y| ≤ 2 * B
    exact (abs_sub _ _).trans (by linarith [hkb x, hkb y]))
  refine ⟨G, (BoundedContinuousFunction.norm_le hB).mpr (fun x => hkb x), hk, ?_⟩
  intro x hx
  change f x = max (-B) (min (g x) B)
  rw [← heq hx, min_eq_left (abs_le.mp (hbound x hx)).2,
    max_eq_right (abs_le.mp (hbound x hx)).1]

/-- Moving lattice tests can be extended without changing the actual integral.
Convergence along lattice approximations yields convergence under the moving
input laws; no continuum-kernel extension is assumed at finite sample size. -/
theorem integral_tendsto_of_lattice_boundedLipschitz
    [TopologicalSpace.SeparableSpace E]
    (P : ℕ → ProbabilityMeasure E) (Q : ProbabilityMeasure E)
    (hP : Tendsto P atTop (𝓝 Q))
    (S : ℕ → Set E) (f : ℕ → E → ℝ) (g : E →ᵇ ℝ)
    (C : ℝ≥0) (hC : 0 < C)
    (hlip : ∀ n, LipschitzOnWith C (f n) (S n))
    (hbound : ∀ n, ∀ x ∈ S n, |f n x| ≤ C)
    (hsupport : ∀ n, ∀ᵐ x ∂(P n : Measure E), x ∈ S n)
    (a : ℕ → E → E)
    (ha : ∀ n x, a n x ∈ S n)
    (ha_lim : ∀ᵐ x ∂(Q : Measure E), Tendsto (fun n => a n x) atTop (𝓝 x))
    (hf_lim : ∀ᵐ x ∂(Q : Measure E),
      Tendsto (fun n => f n (a n x)) atTop (𝓝 (g x))) :
    Tendsto (fun n => ∫ x, f n x ∂(P n : Measure E)) atTop
      (𝓝 (∫ x, g x ∂(Q : Measure E))) := by
  choose G hGnorm hGlip hGeq using fun n =>
    exists_boundedLipschitz_extension (S n) (f n) C C C.coe_nonneg (hlip n) (hbound n)
  have hpoint : ∀ᵐ x ∂(Q : Measure E),
      Tendsto (fun n => G n x) atTop (𝓝 (g x)) := by
    filter_upwards [ha_lim, hf_lim] with x hax hfx
    have hdiff : Tendsto (fun n => G n x - f n (a n x)) atTop (𝓝 0) := by
      apply squeeze_zero_norm (a := fun n => (C : ℝ) * dist x (a n x))
      · intro n
        rw [hGeq n (ha n x), Real.norm_eq_abs, ← Real.dist_eq]
        exact (hGlip n).dist_le_mul x (a n x)
      · simpa using ((tendsto_const_nhds : Tendsto (fun _ : ℕ => x) atTop (𝓝 x)).dist hax).const_mul (C : ℝ)
    simpa only [sub_add_cancel, zero_add] using hdiff.add hfx
  have hresult := integral_tendsto_of_varying_boundedLipschitz
    P Q hP G g C hC hGnorm hGlip hpoint
  apply hresult.congr'
  exact Eventually.of_forall fun n => integral_congr_ae
    ((hsupport n).mono fun x hx => (hGeq n hx).symm)

end FormalDP

namespace FormalDP
section KernelMixtures
variable {X Z : Type*} [MeasurableSpace X] [TopologicalSpace Z]
  [MeasurableSpace Z] [OpensMeasurableSpace Z]

/-- Actual output probability measure of a Markov kernel and an input law. -/
def kernelOutputProbabilityMeasure (K : Kernel X Z) [IsMarkovKernel K]
    (P : ProbabilityMeasure X) : ProbabilityMeasure Z :=
  ⟨K ∘ₘ (P : Measure X), inferInstance⟩

/-- Fiberwise weak convergence integrates against any fixed input law.
This includes compactified outputs and requires no total-variation limit. -/
theorem kernelOutputProbabilityMeasure_tendsto_of_fiberwise
    (K : ℕ → Kernel X Z) [∀ n, IsMarkovKernel (K n)]
    (L : Kernel X Z) [IsMarkovKernel L] (P : ProbabilityMeasure X)
    (hfiber : ∀ᵐ x ∂(P : Measure X),
      Tendsto (fun n => (⟨K n x, inferInstance⟩ : ProbabilityMeasure Z)) atTop
        (@nhds (ProbabilityMeasure Z) ProbabilityMeasure.instTopologicalSpace
          (⟨L x, inferInstance⟩ : ProbabilityMeasure Z))) :
    Tendsto (fun n => kernelOutputProbabilityMeasure (K n) P) atTop
      (𝓝 (kernelOutputProbabilityMeasure L P)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mpr
  intro F
  let G : Z →ᵇ ℝ := BoundedContinuousFunction.comp ((↑) : ℝ≥0 → ℝ)
    NNReal.isometry_coe.lipschitz F
  have hF : Measurable (fun z => (F z : ℝ≥0∞)) := F.continuous.measurable.coe_nnreal_ennreal
  have hbound (z : Z) : (F z : ℝ≥0∞) ≤ ENNReal.ofReal ‖G‖ := by
    rw [← ENNReal.ofReal_coe_nnreal]
    apply ENNReal.ofReal_le_ofReal
    simpa [G] using G.norm_coe_le_norm z
  have hint (N : Kernel X Z) [IsMarkovKernel N] :
      (∫⁻ z, (F z : ℝ≥0∞) ∂(kernelOutputProbabilityMeasure N P : Measure Z)) =
        ∫⁻ x, ∫⁻ z, (F z : ℝ≥0∞) ∂N x ∂(P : Measure X) := by
    exact Measure.lintegral_bind N.aemeasurable hF.aemeasurable
  simp_rw [hint]
  apply tendsto_lintegral_of_dominated_convergence (fun _ => ENNReal.ofReal ‖G‖)
  · intro n
    exact Measurable.lintegral_kernel hF
  · intro n
    exact Eventually.of_forall fun x => by
      calc
        (∫⁻ z, (F z : ℝ≥0∞) ∂K n x) ≤ ∫⁻ z, ENNReal.ofReal ‖G‖ ∂K n x :=
          lintegral_mono hbound
        _ = ENNReal.ofReal ‖G‖ := by simp
  · simp
  · filter_upwards [hfiber] with x hx
    exact ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp hx F

end KernelMixtures
end FormalDP

namespace FormalDP
section LatticeMixtures
variable {X Z : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace.SeparableSpace X] [PseudoMetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]

/-- Uniform TV control on the actual input lattice, fiberwise weak limits
along lattice approximations, and weak input convergence imply convergence
of the actual mixed output laws. The limit test lift is derived internally;
no finite-sample continuum profile kernel is assumed. -/
theorem kernelOutputProbabilityMeasure_tendsto_of_lattice
    (K : ℕ → Kernel X Z) [∀ n, IsMarkovKernel (K n)]
    (L : Kernel X Z) [IsMarkovKernel L]
    (P : ℕ → ProbabilityMeasure X) (Q : ProbabilityMeasure X)
    (hP : Tendsto P atTop (𝓝 Q))
    (S : ℕ → Set X)
    (hsupport : ∀ n, ∀ᵐ x ∂(P n : Measure X), x ∈ S n)
    (a : ℕ → X → X) (ha : ∀ n x, a n x ∈ S n)
    (ha_lim : ∀ x, Tendsto (fun n => a n x) atTop (𝓝 x))
    (D : ℝ≥0)
    (hTV : ∀ n x, x ∈ S n → ∀ y, y ∈ S n →
      (probabilityTV (K n x) (K n y)).toReal ≤ (D : ℝ) * dist x y)
    (hfiber : ∀ x, Tendsto (fun n =>
        (⟨K n (a n x), inferInstance⟩ : ProbabilityMeasure Z)) atTop
      (@nhds (ProbabilityMeasure Z) ProbabilityMeasure.instTopologicalSpace
        (⟨L x, inferInstance⟩ : ProbabilityMeasure Z))) :
    Tendsto (fun n => kernelOutputProbabilityMeasure (K n) (P n)) atTop
      (𝓝 (kernelOutputProbabilityMeasure L Q)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro F
  let f : ℕ → X → ℝ := fun n x => ∫ z, F z ∂K n x
  let g : X → ℝ := fun x => ∫ z, F z ∂L x
  let C : ℝ≥0 := ⟨1 + ‖F‖ + 2 * ‖F‖ * D, by positivity⟩
  have hC : 0 < C := by
    change (0 : ℝ) < 1 + ‖F‖ + 2 * ‖F‖ * D
    positivity
  have hFC : ‖F‖ ≤ (C : ℝ) := by
    change _ ≤ 1 + ‖F‖ + 2 * ‖F‖ * (D : ℝ)
    nlinarith [norm_nonneg F, D.coe_nonneg]
  have hDC : 2 * ‖F‖ * (D : ℝ) ≤ (C : ℝ) := by
    change _ ≤ 1 + ‖F‖ + 2 * ‖F‖ * (D : ℝ)
    nlinarith [norm_nonneg F, D.coe_nonneg]
  have hbound (N : Kernel X Z) [IsMarkovKernel N] (x : X) :
      |∫ z, F z ∂N x| ≤ ‖F‖ := by
    simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const
      (μ := N x) (Eventually.of_forall (fun z => F.norm_coe_le_norm z))
  have hlip : ∀ n, LipschitzOnWith C (f n) (S n) := by
    intro n
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have hb1 := integral_sub_le_probabilityTV_of_bounds (K n x) (K n y)
      F F.continuous.measurable (-‖F‖) ‖F‖
      (fun z => (abs_le.mp (F.norm_coe_le_norm z)).1)
      (fun z => (abs_le.mp (F.norm_coe_le_norm z)).2)
    have hb2 := integral_sub_le_probabilityTV_of_bounds (K n y) (K n x)
      F F.continuous.measurable (-‖F‖) ‖F‖
      (fun z => (abs_le.mp (F.norm_coe_le_norm z)).1)
      (fun z => (abs_le.mp (F.norm_coe_le_norm z)).2)
    rw [probabilityTV_symm] at hb2
    have ht := mul_le_mul_of_nonneg_left (hTV n x hx y hy) (by positivity : 0 ≤ 2 * ‖F‖)
    have hc := mul_le_mul_of_nonneg_right hDC (dist_nonneg (x := x) (y := y))
    change |f n x - f n y| ≤ (C : ℝ) * dist x y
    apply abs_le.mpr
    dsimp [f]
    constructor <;> nlinarith
  have hconv (x : X) : Tendsto (fun n => f n (a n x)) atTop (𝓝 (g x)) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hfiber x) F
  have hglip : LipschitzWith C g := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    exact le_of_tendsto_of_tendsto
      ((hconv x).dist (hconv y))
      (((ha_lim x).dist (ha_lim y)).const_mul (C : ℝ))
      (Eventually.of_forall (fun n => (hlip n).dist_le_mul (a n x) (ha n x) (a n y) (ha n y)))
  let G : X →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨g, hglip.continuous⟩
    (2 * ‖F‖) (by
      intro x y
      rw [Real.dist_eq]
      exact (abs_sub _ _).trans (by dsimp [g]; linarith [hbound L x, hbound L y]))
  have hmain := integral_tendsto_of_lattice_boundedLipschitz P Q hP S f G C hC hlip
    (fun n x _ => (hbound (K n) x).trans hFC) hsupport a ha
    (Eventually.of_forall ha_lim) (Eventually.of_forall hconv)
  have hint (N : Kernel X Z) [IsMarkovKernel N] (μ : ProbabilityMeasure X) :
      (∫ z, F z ∂(kernelOutputProbabilityMeasure N μ : Measure Z)) =
        ∫ x, ∫ z, F z ∂N x ∂(μ : Measure X) := by
    change (∫ z, F z ∂((μ : Measure X).bind N)) = _
    have hFint : Integrable (F : Z → ℝ) ((μ : Measure X).bind N) := F.integrable _
    rw [Measure.comp_eq_comp_const_apply]
    exact ProbabilityTheory.Kernel.integral_comp hFint
  change Tendsto (fun n => ∫ x, ∫ z, F z ∂K n x ∂(P n : Measure X)) atTop
    (𝓝 (∫ x, ∫ z, F z ∂L x ∂(Q : Measure X))) at hmain
  simpa only [hint] using hmain

end LatticeMixtures
end FormalDP

namespace FormalDP

/-- Actual mixtures on changing embedded state spaces converge from their
input laws, lattice TV bound, and fibers. Ambient extensions and their exact
mixed-law identities are constructed internally. -/

theorem kernelOutputProbabilityMeasure_tendsto_of_embedded_lattice
    {X Z : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace.SeparableSpace X]
    [PseudoMetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {A : ℕ → Type*} [∀ n, MeasurableSpace (A n)] [∀ n, Nonempty (A n)]
    (e : ∀ n, A n → X) (he : ∀ n, MeasurableEmbedding (e n))
    (K : ∀ n, Kernel (A n) Z) [∀ n, IsMarkovKernel (K n)]
    (P : ∀ n, ProbabilityMeasure (A n))
    (Q : ProbabilityMeasure X)
    (hP : Tendsto (fun n => (P n).map (he n).measurable.aemeasurable) atTop (𝓝 Q))
    (L : Kernel X Z) [IsMarkovKernel L]
    (a : ∀ n, X → A n)
    (ha : ∀ x, Tendsto (fun n => e n (a n x)) atTop (𝓝 x))
    (D : ℝ≥0)
    (hTV : ∀ n c c', (probabilityTV (K n c) (K n c')).toReal ≤
      (D : ℝ) * dist (e n c) (e n c'))
    (hfiber : ∀ x, Tendsto (fun n =>
      (⟨K n (a n x), inferInstance⟩ : ProbabilityMeasure Z)) atTop
        (@nhds (ProbabilityMeasure Z) ProbabilityMeasure.instTopologicalSpace (⟨L x, inferInstance⟩ : ProbabilityMeasure Z))) :
    Tendsto (fun n => kernelOutputProbabilityMeasure (K n) (P n)) atTop
      (𝓝 (kernelOutputProbabilityMeasure L Q)) := by
  choose N hN hNe hmix using fun n =>
    exists_kernel_extension_of_measurableEmbedding (e n) (he n) (K n)
  letI (n : ℕ) : IsMarkovKernel (N n) := hN n
  have hsupport : ∀ n, ∀ᵐ x ∂((P n).map (he n).measurable.aemeasurable : Measure X),
      x ∈ Set.range (e n) := by
    intro n
    apply (ae_map_iff (he n).measurable.aemeasurable ?_).2
    · exact Eventually.of_forall (fun c => ⟨c, rfl⟩)
    · exact (he n).measurableSet_range
  have htv : ∀ n x, x ∈ Set.range (e n) → ∀ y, y ∈ Set.range (e n) →
      (probabilityTV (N n x) (N n y)).toReal ≤ (D : ℝ) * dist x y := by
    rintro n _ ⟨c, rfl⟩ _ ⟨c', rfl⟩
    simpa only [hNe] using hTV n c c'
  have hf : ∀ x, Tendsto (fun n =>
      (⟨N n (e n (a n x)), inferInstance⟩ : ProbabilityMeasure Z)) atTop
      (@nhds (ProbabilityMeasure Z) ProbabilityMeasure.instTopologicalSpace (⟨L x, inferInstance⟩ : ProbabilityMeasure Z)) := by
    intro x
    simpa only [hNe] using hfiber x
  have h := kernelOutputProbabilityMeasure_tendsto_of_lattice N L
    (fun n => (P n).map (he n).measurable.aemeasurable) Q hP
    (fun n => Set.range (e n)) hsupport (fun n x => e n (a n x))
    (fun n x => ⟨a n x, rfl⟩) ha D htv hf
  have hout (n : ℕ) : kernelOutputProbabilityMeasure (N n)
      ((P n).map (he n).measurable.aemeasurable) =
      kernelOutputProbabilityMeasure (K n) (P n) := by
    apply Subtype.ext
    exact hmix n (P n)
  simpa only [hout] using h
end FormalDP
