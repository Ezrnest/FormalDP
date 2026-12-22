import FormalDP.Privacy.ApproximateDPComposition
import FormalDP.Probability.TestingDivergence
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.Order

/-!
# Weak closure for event-wise approximate DP

The DP lower-bound arguments pass event inequalities through limits of output
laws.  This file isolates the measure-level fact from any particular weak
convergence metric: convergence of every measurable event, together with
convergence of the affine coefficient and defect, is enough.  A kernel-level
wrapper then applies the fact to every ordered pair in an input relation.
On Borel metric output spaces, the final weak-convergence theorem additionally
recovers all measurable events by continuous closed-set approximation and
regularity, without assuming setwise convergence.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology BoundedContinuousFunction
namespace FormalDP

variable {Y : Type*} [MeasurableSpace Y]

/-! ### Measure-level affine closure -/

/-- An affine hockey-stick inequality is closed under setwise convergence of
both probability measures and of its coefficient and defect.  The explicit
`hcoef` assumption is needed because multiplication on `ℝ≥0∞` is not
globally continuous at the indeterminate corner `0 * ∞`; probability laws make
the second factor finite, while the coefficient limit is required finite. -/
theorem measure_affine_le_limit_of_tendsto
    (P Q : ℕ → Measure Y) (P_lim Q_lim : Measure Y)
    [∀ n, IsProbabilityMeasure (P n)] [∀ n, IsProbabilityMeasure (Q n)]
    [IsProbabilityMeasure P_lim] [IsProbabilityMeasure Q_lim]
    (c b : ℕ → ℝ≥0∞) (c_lim b_lim : ℝ≥0∞)
    (hP : ∀ A : Set Y, MeasurableSet A →
      Tendsto (fun n => P n A) atTop (𝓝 (P_lim A)))
    (hQ : ∀ A : Set Y, MeasurableSet A →
      Tendsto (fun n => Q n A) atTop (𝓝 (Q_lim A)))
    (hc : Tendsto c atTop (𝓝 c_lim))
    (hb : Tendsto b atTop (𝓝 b_lim))
    (hcoef : c_lim ≠ ∞)
    (h : ∀ (n : ℕ) (A : Set Y), MeasurableSet A →
      Q n A ≤ c n * P n A + b n) :
    ∀ A : Set Y, MeasurableSet A → Q_lim A ≤ c_lim * P_lim A + b_lim := by
  intro A hA
  have hprod : Tendsto (fun n => c n * P n A) atTop
      (𝓝 (c_lim * P_lim A)) := by
    have hm := ENNReal.tendsto_mul (a := c_lim) (b := P_lim A)
      (Or.inr (measure_ne_top _ _)) (Or.inr hcoef)
    exact hm.comp (hc.prodMk_nhds (hP A hA))
  have hrhs : Tendsto (fun n => c n * P n A + b n) atTop
      (𝓝 (c_lim * P_lim A + b_lim)) := hprod.add hb
  have hpair : Tendsto (fun n => (Q n A, c n * P n A + b n)) atTop
      (𝓝 (Q_lim A, c_lim * P_lim A + b_lim)) :=
    (hQ A hA).prodMk_nhds hrhs
  have hclosed : IsClosed {p : ℝ≥0∞ × ℝ≥0∞ | p.1 ≤ p.2} :=
    isClosed_le continuous_fst continuous_snd
  exact hclosed.mem_of_tendsto hpair
    (Eventually.of_forall (fun n => h n A hA))

/-! ### Weak convergence through continuous tests -/

/--
The continuous-test part of affine approximate-DP closure.

Weak convergence controls integrals of bounded continuous functions, rather
than the value of an arbitrary measurable event.  Consequently this theorem
records exactly the conclusion available from weak convergence: an affine
inequality for every bounded continuous test taking values in `[0, 1]`.
The event-wise conclusion requires the stronger setwise hypothesis in
`measure_affine_le_limit_of_tendsto` (or an additional regularity argument).
-/
theorem boundedContinuous_affine_integral_le_limit_of_tendsto
    {Y : Type*} [MeasurableSpace Y] [TopologicalSpace Y] [OpensMeasurableSpace Y]
    (P Q : ℕ → ProbabilityMeasure Y)
    (P_lim Q_lim : ProbabilityMeasure Y)
    (hP : Tendsto P atTop (𝓝 P_lim))
    (hQ : Tendsto Q atTop (𝓝 Q_lim))
    (c b : ℕ → ℝ) (c_lim b_lim : ℝ)
    (hc : Tendsto c atTop (𝓝 c_lim))
    (hb : Tendsto b atTop (𝓝 b_lim))
    (h : ∀ (n : ℕ) (f : Y →ᵇ ℝ),
      (∀ y, 0 ≤ f y) → (∀ y, f y ≤ 1) →
        (∫ y, f y ∂(P n : Measure Y)) ≤
          c n * (∫ y, f y ∂(Q n : Measure Y)) + b n) :
    ∀ f : Y →ᵇ ℝ,
      (∀ y, 0 ≤ f y) → (∀ y, f y ≤ 1) →
        (∫ y, f y ∂(P_lim : Measure Y)) ≤
          c_lim * (∫ y, f y ∂(Q_lim : Measure Y)) + b_lim := by
  intro f hf0 hf1
  have hP_f := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hP) f
  have hQ_f := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hQ) f
  have hprod : Tendsto
      (fun n => c n * (∫ y, f y ∂(Q n : Measure Y))) atTop
      (𝓝 (c_lim * (∫ y, f y ∂(Q_lim : Measure Y)))) := by
    exact hc.mul hQ_f
  have hrhs : Tendsto
      (fun n => c n * (∫ y, f y ∂(Q n : Measure Y)) + b n) atTop
      (𝓝 (c_lim * (∫ y, f y ∂(Q_lim : Measure Y)) + b_lim)) :=
    hprod.add hb
  have hpair : Tendsto
      (fun n => ((∫ y, f y ∂(P n : Measure Y)),
        c n * (∫ y, f y ∂(Q n : Measure Y)) + b n)) atTop
      (𝓝 ((∫ y, f y ∂(P_lim : Measure Y)),
        c_lim * (∫ y, f y ∂(Q_lim : Measure Y)) + b_lim)) :=
    hP_f.prodMk_nhds hrhs
  have hclosed : IsClosed {p : ℝ × ℝ | p.1 ≤ p.2} :=
    isClosed_le continuous_fst continuous_snd
  exact hclosed.mem_of_tendsto hpair
    (Eventually.of_forall (fun n => h n f hf0 hf1))

/-!
The continuous-test certificate gives the corresponding affine inequality on
closed events.  This is the one-sided Borel bridge supplied by
`HasOuterApproxClosed`: a closed-set indicator is approximated from above by
bounded continuous `[0, 1]`-valued functions.  The result deliberately stops
at closed events; an inequality for every Borel event needs either the
continuity-set hypothesis below or a separate regularity argument.
-/
theorem measure_affine_le_of_closed_of_boundedContinuous_lintegral
    {Y : Type*} [MeasurableSpace Y] [TopologicalSpace Y]
    [OpensMeasurableSpace Y] [HasOuterApproxClosed Y]
    (P Q : Measure Y) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (c b : ℝ≥0∞) (hcoef : c ≠ ∞)
    (h : ∀ f : (Y →ᵇ NNReal),
      (∫⁻ y, (f y : ℝ≥0∞) ∂Q) ≤
        c * (∫⁻ y, (f y : ℝ≥0∞) ∂P) + b) :
    ∀ F : Set Y, IsClosed F → Q F ≤ c * P F + b := by
  intro F hF
  let fseq : ℕ → (Y →ᵇ NNReal) := hF.apprSeq
  have hQ : Tendsto (fun k => ∫⁻ y, (fseq k y : ℝ≥0∞) ∂Q) atTop
      (𝓝 (Q F)) := by
    exact HasOuterApproxClosed.tendsto_lintegral_apprSeq hF Q
  have hP : Tendsto (fun k => ∫⁻ y, (fseq k y : ℝ≥0∞) ∂P) atTop
      (𝓝 (P F)) := by
    exact HasOuterApproxClosed.tendsto_lintegral_apprSeq hF P
  have hprod : Tendsto
      (fun k => c * (∫⁻ y, (fseq k y : ℝ≥0∞) ∂P)) atTop
      (𝓝 (c * P F)) := by
    exact ENNReal.Tendsto.const_mul hP (Or.inr hcoef)
  have hrhs : Tendsto
      (fun k => c * (∫⁻ y, (fseq k y : ℝ≥0∞) ∂P) + b) atTop
      (𝓝 (c * P F + b)) := hprod.add tendsto_const_nhds
  have hpair : Tendsto
      (fun k => ((∫⁻ y, (fseq k y : ℝ≥0∞) ∂Q),
        c * (∫⁻ y, (fseq k y : ℝ≥0∞) ∂P) + b)) atTop
      (𝓝 (Q F, c * P F + b)) := hQ.prodMk_nhds hrhs
  have hclosed : IsClosed {p : ℝ≥0∞ × ℝ≥0∞ | p.1 ≤ p.2} :=
    isClosed_le continuous_fst continuous_snd
  exact hclosed.mem_of_tendsto hpair
    (Eventually.of_forall (fun k => h (fseq k)))

/--
A bounded-continuous affine inequality extends from closed events to all
measurable events when the left-hand output law is weakly regular.  The proof
uses inner approximation of the event by closed sets; hence only `Q` needs
weak regularity, while `P` enters through monotonicity.  In particular, on a
pseudometrizable Borel output space a finite `Q` has this property by the
Mathlib regularity instance.  This is the explicit regularity hypothesis
needed to recover all Borel events from the continuous-test certificate.
-/
theorem measure_affine_le_of_boundedContinuous_lintegral
    {Y : Type*} [MeasurableSpace Y] [TopologicalSpace Y]
    [OpensMeasurableSpace Y] [HasOuterApproxClosed Y]
    (P Q : Measure Y) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    [Q.WeaklyRegular]
    (c b : ℝ≥0∞) (hcoef : c ≠ ∞)
    (h : ∀ f : (Y →ᵇ NNReal),
      (∫⁻ y, (f y : ℝ≥0∞) ∂Q) ≤
        c * (∫⁻ y, (f y : ℝ≥0∞) ∂P) + b) :
    ∀ A : Set Y, MeasurableSet A → Q A ≤ c * P A + b := by
  intro A hA
  have hAQ : Q A = ⨆ (F : Set Y) (_ : F ⊆ A) (_ : IsClosed F), Q F :=
    hA.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top Q A)
  rw [hAQ]
  apply iSup_le
  intro F
  apply iSup_le
  intro hFA
  apply iSup_le
  intro hF
  calc
    Q F ≤ c * P F + b :=
      measure_affine_le_of_closed_of_boundedContinuous_lintegral P Q c b hcoef h F hF
    _ ≤ c * P A + b := by
      gcongr

/--
The event-wise affine inequality passes through weak convergence on any fixed
continuity set.  The two null-frontier hypotheses are stated separately
because the two ordered output laws can have different boundaries.  This is
the precise weak-convergence boundary available without a general
regularity theorem that recovers all Borel events from continuous tests.
-/
theorem measure_affine_le_of_null_frontier_of_weak_tendsto
    {Y : Type*} [MeasurableSpace Y] [TopologicalSpace Y]
    [OpensMeasurableSpace Y] [HasOuterApproxClosed Y]
    (P Q : ℕ → ProbabilityMeasure Y)
    (P_lim Q_lim : ProbabilityMeasure Y)
    (hP : Tendsto P atTop (𝓝 P_lim))
    (hQ : Tendsto Q atTop (𝓝 Q_lim))
    (A : Set Y) (_hA : MeasurableSet A)
    (hP_boundary : (P_lim : Measure Y) (frontier A) = 0)
    (hQ_boundary : (Q_lim : Measure Y) (frontier A) = 0)
    (c b : ℕ → ℝ≥0∞) (c_lim b_lim : ℝ≥0∞)
    (hc : Tendsto c atTop (𝓝 c_lim))
    (hb : Tendsto b atTop (𝓝 b_lim))
    (hcoef : c_lim ≠ ∞)
    (h : ∀ n : ℕ,
      (Q n : Measure Y) A ≤ c n * (P n : Measure Y) A + b n) :
    (Q_lim : Measure Y) A ≤ c_lim * (P_lim : Measure Y) A + b_lim := by
  have hP_A : Tendsto (fun n => (P n : Measure Y) A) atTop
      (𝓝 ((P_lim : Measure Y) A)) :=
    ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hP hP_boundary
  have hQ_A : Tendsto (fun n => (Q n : Measure Y) A) atTop
      (𝓝 ((Q_lim : Measure Y) A)) :=
    ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hQ hQ_boundary
  have hprod : Tendsto (fun n => c n * (P n : Measure Y) A) atTop
      (𝓝 (c_lim * (P_lim : Measure Y) A)) := by
    have hm := ENNReal.tendsto_mul (a := c_lim) (b := (P_lim : Measure Y) A)
      (Or.inr (measure_ne_top _ _)) (Or.inr hcoef)
    exact hm.comp (hc.prodMk_nhds hP_A)
  have hrhs : Tendsto
      (fun n => c n * (P n : Measure Y) A + b n) atTop
      (𝓝 (c_lim * (P_lim : Measure Y) A + b_lim)) := hprod.add hb
  have hpair : Tendsto
      (fun n => ((Q n : Measure Y) A,
        c n * (P n : Measure Y) A + b n)) atTop
      (𝓝 ((Q_lim : Measure Y) A,
        c_lim * (P_lim : Measure Y) A + b_lim)) :=
    hQ_A.prodMk_nhds hrhs
  have hclosed : IsClosed {p : ℝ≥0∞ × ℝ≥0∞ | p.1 ≤ p.2} :=
    isClosed_le continuous_fst continuous_snd
  exact hclosed.mem_of_tendsto hpair
    (Eventually.of_forall h)

/-! ### Kernel-level wrapper -/

/-- Event-wise approximate DP is preserved by setwise limits of Markov kernels.
The relation is arbitrary and remains fixed throughout the limit. -/
theorem IsApproxDPKernel.limit_of_tendsto
    {D Z : Type*} [MeasurableSpace D] [MeasurableSpace Z]
    (K : ℕ → Kernel D Z) (K_lim : Kernel D Z)
    (hmarkov : ∀ n : ℕ, IsMarkovKernel (K n)) (hmarkov_lim : IsMarkovKernel K_lim)
    {R : D → D → Prop} {ε δ : ℕ → ℝ} {ε_lim δ_lim : ℝ}
    (hK : ∀ n, IsApproxDPKernel (K n) R (ε n) (δ n))
    (hKlim : ∀ x : D, ∀ A : Set Z, MeasurableSet A →
      Tendsto (fun n => K n x A) atTop (𝓝 (K_lim x A)))
    (hε : Tendsto (fun n => approxDPFactor (ε n)) atTop
      (𝓝 (approxDPFactor ε_lim)))
    (hδ : Tendsto (fun n => approxDPDefect (δ n)) atTop
      (𝓝 (approxDPDefect δ_lim))) :
    IsApproxDPKernel K_lim R ε_lim δ_lim := by
  intro x y hxy
  letI : IsMarkovKernel K_lim := hmarkov_lim
  letI : ∀ n : ℕ, IsMarkovKernel (K n) := hmarkov
  apply measure_affine_le_limit_of_tendsto
    (P := fun n => K n y) (Q := fun n => K n x)
    (P_lim := K_lim y) (Q_lim := K_lim x)
    (c := fun n => approxDPFactor (ε n))
    (b := fun n => approxDPDefect (δ n))
    (c_lim := approxDPFactor ε_lim) (b_lim := approxDPDefect δ_lim)
  · intro B hB
    exact hKlim y B hB
  · intro B hB
    exact hKlim x B hB
  · exact hε
  · exact hδ
  · exact ENNReal.ofReal_ne_top
  · intro n B hB
    exact hK n x y hxy B hB

/-- The mechanism-level form of the closure theorem.  The limiting output
law is supplied on every dataset and measurable event; no density or common
dominating measure is needed. -/
theorem IsApproxDP.limit_of_tendsto
    {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z] {n : ℕ}
    (M : ℕ → Mechanism X Z n) (M_lim : Mechanism X Z n)
    {ε δ : ℕ → ℝ} {ε_lim δ_lim : ℝ}
    (hM : ∀ j, IsApproxDP (M j) (ε j) (δ j))
    (hMlim : ∀ S : Dataset X n, ∀ A : Set Z, MeasurableSet A →
      Tendsto (fun j => (M j).kernel S A) atTop
        (𝓝 (M_lim.kernel S A)))
    (hε : Tendsto (fun j => approxDPFactor (ε j)) atTop
      (𝓝 (approxDPFactor ε_lim)))
    (hδ : Tendsto (fun j => approxDPDefect (δ j)) atTop
      (𝓝 (approxDPDefect δ_lim))) :
    IsApproxDP M_lim ε_lim δ_lim := by
  exact IsApproxDPKernel.limit_of_tendsto
    (K := fun j => (M j).kernel) (K_lim := M_lim.kernel)
    (hmarkov := fun _ => inferInstance) (hmarkov_lim := inferInstance)
    (fun j => hM j) hMlim hε hδ

/-- A convenient form of setwise approximate-DP closure whose budget
parameters themselves converge in `ℝ`.  Continuity of `exp` and `ofReal`
supplies the factor and defect convergence required by
`IsApproxDP.limit_of_tendsto`. -/
theorem IsApproxDP.limit_of_tendsto_parameters
    {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z] {n : ℕ}
    (M : ℕ → Mechanism X Z n) (M_lim : Mechanism X Z n)
    {ε δ : ℕ → ℝ} {ε_lim δ_lim : ℝ}
    (hM : ∀ j, IsApproxDP (M j) (ε j) (δ j))
    (hMlim : ∀ S : Dataset X n, ∀ A : Set Z, MeasurableSet A →
      Tendsto (fun j => (M j).kernel S A) atTop
        (𝓝 (M_lim.kernel S A)))
    (hε : Tendsto ε atTop (𝓝 ε_lim))
    (hδ : Tendsto δ atTop (𝓝 δ_lim)) :
    IsApproxDP M_lim ε_lim δ_lim := by
  apply IsApproxDP.limit_of_tendsto M M_lim hM hMlim
  · change Tendsto (ENNReal.ofReal ∘ Real.exp ∘ ε) atTop
      (𝓝 (ENNReal.ofReal (Real.exp ε_lim)))
    exact (ENNReal.continuous_ofReal.tendsto _).comp
      ((Real.continuous_exp.tendsto _).comp hε)
  · change Tendsto (ENNReal.ofReal ∘ δ) atTop (𝓝 (ENNReal.ofReal δ_lim))
    exact (ENNReal.continuous_ofReal.tendsto _).comp hδ


/-- On a Borel metric output space, an eventwise affine probability bound is
closed under weak convergence of both laws. No continuity-set restriction is
needed: continuous approximations of closed events and inner regularity
recover every measurable event. -/
theorem measure_affine_le_of_weak_tendsto
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (P Q : ℕ → ProbabilityMeasure Y) (P_lim Q_lim : ProbabilityMeasure Y)
    (hP : Tendsto P atTop (𝓝 P_lim)) (hQ : Tendsto Q atTop (𝓝 Q_lim))
    (c b : ℝ≥0∞) (hc : c ≠ ∞)
    (h : ∀ n (A : Set Y), MeasurableSet A →
      (P n : Measure Y) A ≤ c * (Q n : Measure Y) A + b) :
    ∀ A : Set Y, MeasurableSet A →
      (P_lim : Measure Y) A ≤ c * (Q_lim : Measure Y) A + b := by
  have hclosed (F : Set Y) (hF : IsClosed F) :
      (P_lim : Measure Y) F ≤ c * (Q_lim : Measure Y) F + b := by
    have hf (j : ℕ) :
        (∫⁻ y, (hF.apprSeq j y : ℝ≥0∞) ∂(P_lim : Measure Y)) ≤
          c * (∫⁻ y, (hF.apprSeq j y : ℝ≥0∞) ∂(Q_lim : Measure Y)) + b := by
      have hp := ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp hP (hF.apprSeq j)
      have hq := ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp hQ (hF.apprSeq j)
      have hr := (ENNReal.Tendsto.const_mul hq (Or.inr hc)).add
        (tendsto_const_nhds (x := b))
      apply le_of_tendsto_of_tendsto hp hr
      filter_upwards [] with n
      let φ : RandomizedTest Y :=
        ⟨(fun y => (hF.apprSeq j y : ℝ≥0∞)),
          (hF.apprSeq j).continuous.measurable.coe_nnreal_ennreal,
          (fun y => by exact_mod_cast HasOuterApproxClosed.apprSeq_apply_le_one hF j y)⟩
      exact randomizedTest_rejection_le_of_event_le (Q n : Measure Y) (P n : Measure Y)
        c b (h n) φ
    have hp := HasOuterApproxClosed.tendsto_lintegral_apprSeq hF (P_lim : Measure Y)
    have hq := HasOuterApproxClosed.tendsto_lintegral_apprSeq hF (Q_lim : Measure Y)
    exact le_of_tendsto_of_tendsto hp
      ((ENNReal.Tendsto.const_mul hq (Or.inr hc)).add tendsto_const_nhds)
      (Eventually.of_forall hf)
  intro A hA
  rw [hA.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top (P_lim : Measure Y) A)]
  refine iSup_le fun F => iSup_le fun hFA => iSup_le fun hF => ?_
  exact (hclosed F hF).trans (add_le_add (mul_le_mul' le_rfl (measure_mono hFA)) le_rfl)


/-! ### Weak closure with eventual and varying affine parameters -/

theorem measure_affine_le_of_weak_tendsto_of_eventually
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (P Q : ℕ → ProbabilityMeasure Y) (P_lim Q_lim : ProbabilityMeasure Y)
    (hP : Tendsto P atTop (𝓝 P_lim)) (hQ : Tendsto Q atTop (𝓝 Q_lim))
    (c b : ENNReal) (hc : c ≠ ∞)
    (h : ∀ᶠ n in atTop, ∀ (A : Set Y), MeasurableSet A →
      (P n : Measure Y) A ≤ c * (Q n : Measure Y) A + b) :
    ∀ A : Set Y, MeasurableSet A →
      (P_lim : Measure Y) A ≤ c * (Q_lim : Measure Y) A + b := by
  have hclosed (F : Set Y) (hF : IsClosed F) :
      (P_lim : Measure Y) F ≤ c * (Q_lim : Measure Y) F + b := by
    have hf (j : ℕ) :
        (∫⁻ y, (hF.apprSeq j y : ENNReal) ∂(P_lim : Measure Y)) ≤
          c * (∫⁻ y, (hF.apprSeq j y : ENNReal) ∂(Q_lim : Measure Y)) + b := by
      have hp := ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp hP (hF.apprSeq j)
      have hq := ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp hQ (hF.apprSeq j)
      have hr := (ENNReal.Tendsto.const_mul hq (Or.inr hc)).add
        (tendsto_const_nhds (x := b))
      apply le_of_tendsto_of_tendsto hp hr
      filter_upwards [h] with n hn
      let φ : RandomizedTest Y :=
        ⟨(fun y => (hF.apprSeq j y : ENNReal)),
          (hF.apprSeq j).continuous.measurable.coe_nnreal_ennreal,
          (fun y => by exact_mod_cast HasOuterApproxClosed.apprSeq_apply_le_one hF j y)⟩
      exact randomizedTest_rejection_le_of_event_le (Q n : Measure Y) (P n : Measure Y)
        c b hn φ
    have hp := HasOuterApproxClosed.tendsto_lintegral_apprSeq hF (P_lim : Measure Y)
    have hq := HasOuterApproxClosed.tendsto_lintegral_apprSeq hF (Q_lim : Measure Y)
    exact le_of_tendsto_of_tendsto hp
      ((ENNReal.Tendsto.const_mul hq (Or.inr hc)).add tendsto_const_nhds)
      (Eventually.of_forall hf)
  intro A hA
  rw [hA.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top (P_lim : Measure Y) A)]
  refine iSup_le fun F => iSup_le fun hFA => iSup_le fun hF => ?_
  exact (hclosed F hF).trans (add_le_add (mul_le_mul' le_rfl (measure_mono hFA)) le_rfl)

theorem measure_affine_le_of_weak_tendsto_of_tendsto
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (P Q : ℕ → ProbabilityMeasure Y) (P_lim Q_lim : ProbabilityMeasure Y)
    (hP : Tendsto P atTop (𝓝 P_lim)) (hQ : Tendsto Q atTop (𝓝 Q_lim))
    (c b : ℕ → ENNReal) (c_lim b_lim : ENNReal)
    (hc : Tendsto c atTop (𝓝 c_lim)) (hb : Tendsto b atTop (𝓝 b_lim))
    (hcoef : c_lim ≠ ∞)
    (h : ∀ᶠ n in atTop, ∀ (A : Set Y), MeasurableSet A →
      (P n : Measure Y) A ≤ c n * (Q n : Measure Y) A + b n) :
    ∀ A : Set Y, MeasurableSet A →
      (P_lim : Measure Y) A ≤ c_lim * (Q_lim : Measure Y) A + b_lim := by
  intro A hA
  by_cases hbtop : b_lim = ∞
  · simp [hbtop]
  have hbase : c_lim * (Q_lim : Measure Y) A + b_lim ≠ ∞ := by
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hcoef (measure_ne_top _ _), hbtop⟩
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε hbasefin
  let e : ENNReal := ((ε / 2 : NNReal) : ENNReal)
  have hepos : (0 : ENNReal) < e := by
    change (0 : ENNReal) < ((ε / 2 : NNReal) : ENNReal)
    exact ENNReal.coe_pos.mpr (half_pos hε)
  have henep : e ≠ 0 := ne_of_gt hepos
  have hefin : e ≠ ∞ := by
    change ((ε / 2 : NNReal) : ENNReal) ≠ ∞
    exact ENNReal.coe_ne_top
  have hce : c_lim < c_lim + e := ENNReal.lt_add_right hcoef henep
  have hbe : b_lim < b_lim + e := ENNReal.lt_add_right hbtop henep
  have hce' : ∀ᶠ n in atTop, c n ≤ c_lim + e :=
    (hc.eventually (Iio_mem_nhds hce)).mono fun n hn => hn.le
  have hbe' : ∀ᶠ n in atTop, b n ≤ b_lim + e :=
    (hb.eventually (Iio_mem_nhds hbe)).mono fun n hn => hn.le
  have henv : ∀ᶠ n in atTop, ∀ B : Set Y, MeasurableSet B →
      (P n : Measure Y) B ≤ (c_lim + e) * (Q n : Measure Y) B + (b_lim + e) := by
    filter_upwards [h, hce', hbe'] with n hn hcn hbn B hB
    exact (hn B hB).trans (add_le_add (by gcongr) hbn)
  have hε := measure_affine_le_of_weak_tendsto_of_eventually P Q P_lim Q_lim hP hQ (c_lim + e) (b_lim + e)
    (by exact ENNReal.add_ne_top.mpr ⟨hcoef, hefin⟩) henv A hA
  have hq : (Q_lim : Measure Y) A ≤ 1 := by
    calc
      (Q_lim : Measure Y) A ≤ (Q_lim : Measure Y) Set.univ := measure_mono (subset_univ A)
      _ = 1 := measure_univ
  have hcalc : (c_lim + e) * (Q_lim : Measure Y) A + (b_lim + e)
      ≤ (c_lim * (Q_lim : Measure Y) A + b_lim) + (e + e) := by
    calc
      (c_lim + e) * (Q_lim : Measure Y) A + (b_lim + e) =
          (c_lim * (Q_lim : Measure Y) A + b_lim) +
            (e * (Q_lim : Measure Y) A + e) := by
              rw [add_mul]
              ac_rfl
      _ ≤ (c_lim * (Q_lim : Measure Y) A + b_lim) + (e + e) := by
        gcongr
        exact mul_le_of_le_one_right (by positivity) hq
  have he : e + e = (ε : ENNReal) := by
    change ((ε / 2 : NNReal) : ENNReal) + ((ε / 2 : NNReal) : ENNReal) = (ε : ENNReal)
    rw [← ENNReal.coe_add]
    exact_mod_cast add_halves ε
  exact hε.trans (hcalc.trans_eq (by rw [he]))


end FormalDP
end
