import Mathlib.Probability.ConditionalExpectation
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.MeasureTheory.Integral.Prod
import FormalDP.Probability.IID

/-!
# Probability / BoundedDifference

Toolkit for bounded-difference (McDiarmid) concentration.

Mathlib has the *unconditional* Hoeffding bound through `HasSubgaussianMGF`
(and the bounded-input constructor for it), but no bounded-difference inequality:
the available concentration statements combine **independent** variables, whereas
a bounded-difference functional of an iid sample is not a sum of independent
terms.  The privacy-regime construction needs exactly that gap closed, for
`Fₙ,ₘ = (γₙ/2) Σ_j |N_j − n p_θ,j|` in `eq:ambient-histogram-mgf`:
`log E e^{t(Fₙ,ₘ − E Fₙ,ₘ)} ≤ t² n γₙ²/8`.

Taking the dual representation `Σ_j |Z_j| = sup_{ε∈{±1}^d} ⟨ε, Z⟩` instead does
*not* work: the union bound over the corner set leaves an additive `d_m log 2`
term, and `R_n² · d_m log 2 → 0` is not available in the slow-diagonal conditions,
so the constant would be wrong rather than merely loose.

Planned contents, in dependency order:

1. `exp_le_chord`: the chord inequality for the exponential on `[a, b]`;
2. conditional Hoeffding: for a σ-algebra `m`, `a ≤ X ≤ b` a.e. and
   `E[X | m] = 0` a.e., `E[e^{tX} | m] ≤ e^{t²(b−a)²/8}` a.e. — obtained from (1)
   by `condExp_mono`, `condExp_add`, and `condExp_of_stronglyMeasurable` for the
   linear term, together with the scalar bound `(b e^{ta} − a e^{tb})/(b−a) ≤
   e^{t²(b−a)²/8}`;
3. the McDiarmid assembly: splitting off the last coordinate of the sample,
   applying (2) pointwise in the remaining coordinates and inducting on the
   number of coordinates gives the bounded-difference bound
   `E e^{t(f − E f)} ≤ e^{t² Σ i, (c i)²/8}`.

All three are provided.  The scalar bound in (2) is reduced to Mathlib's
unconditional Hoeffding bound for the explicit two-point law `twoPointLaw a b`,
so no derivative or logarithm is involved.  Nothing in this file is used by the
manuscript formalization yet.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace FormalDP

/-- Hoeffding's chord inequality: on `[a, b]` the exponential lies below the chord
joining its endpoint values, with the parameter `t ≥ 0` carried along.  This is
the pointwise input of the conditional Hoeffding lemma. -/
theorem exp_le_chord {a b z t : ℝ} (hab : a ≤ b) (hz : z ∈ Set.Icc a b)
    (hba : 0 < b - a) (ht : 0 ≤ t) :
    Real.exp (t * z) ≤
      ((b - z) * Real.exp (t * a) + (z - a) * Real.exp (t * b)) / (b - a) := by
  have h1 : 0 ≤ (b - z) / (b - a) := div_nonneg (sub_nonneg.mpr hz.2) hba.le
  have h2 : 0 ≤ (z - a) / (b - a) := div_nonneg (sub_nonneg.mpr hz.1) hba.le
  have hsum : (b - z) / (b - a) + (z - a) / (b - a) = 1 := by
    field_simp
    ring
  have hcombo : ((b - z) / (b - a)) • (t * a) + ((z - a) / (b - a)) • (t * b) = t * z := by
    rw [smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  have hconv := convexOn_exp.2 (Set.mem_univ (t * a)) (Set.mem_univ (t * b)) h1 h2 hsum
  rw [hcombo] at hconv
  rw [smul_eq_mul, smul_eq_mul] at hconv
  refine hconv.trans (le_of_eq ?_)
  field_simp

/-! ## The two-point law and the scalar Hoeffding bound

The scalar step of Hoeffding's lemma is isolated here as a statement about an
explicit two-point probability law, so that no derivative or logarithm is needed:
for `a ≤ 0 ≤ b` the weights `b/(b−a)` at `a` and `−a/(b−a)` at `b` give a
mean-zero probability measure supported in `[a, b]`, and Mathlib's unconditional
Hoeffding bound for interval-supported variables turns into
`(b e^{ta} − a e^{tb})/(b−a) ≤ e^{t²(b−a)²/8}`. -/

/-- The two-point law with weights `b/(b-a)` at `a` and `-a/(b-a)` at `b`.
For `a ≤ 0 ≤ b` and `a < b` this is a mean-zero probability measure on `[a, b]`. -/
def twoPointLaw (a b : ℝ) : Measure ℝ :=
  ENNReal.ofReal (b / (b - a)) • Measure.dirac a +
    ENNReal.ofReal (-a / (b - a)) • Measure.dirac b

private lemma integrable_dirac_real (a : ℝ) (g : ℝ → ℝ) : Integrable g (Measure.dirac a) := by
  refine (integrable_const (g a)).congr ?_
  filter_upwards [(ae_dirac_iff (by simp)).2 rfl] with x hx
  rw [hx]

/-- The two-point law of a pair `a < b` straddling the origin is a probability measure. -/
theorem twoPointLaw_isProbability {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) (hab : a < b) :
    IsProbabilityMeasure (twoPointLaw a b) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have h1 : 0 ≤ b / (b - a) := div_nonneg hb hba.le
  have h2 : 0 ≤ -a / (b - a) := div_nonneg (neg_nonneg.mpr ha) hba.le
  refine ⟨?_⟩
  have hsum : b / (b - a) + -a / (b - a) = 1 := by
    field_simp
    ring
  rw [twoPointLaw, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ a), Measure.dirac_apply_of_mem (Set.mem_univ b)]
  simp only [smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add h1 h2, hsum, ENNReal.ofReal_one]

/-- The two-point law has mean zero. -/
theorem twoPointLaw_integral_id {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) (hab : a < b) :
    ∫ x, x ∂(twoPointLaw a b) = 0 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have h1 : 0 ≤ b / (b - a) := div_nonneg hb hba.le
  have h2 : 0 ≤ -a / (b - a) := div_nonneg (neg_nonneg.mpr ha) hba.le
  have hone : ENNReal.ofReal (b / (b - a)) ≠ ∞ := ENNReal.ofReal_lt_top.ne
  have htwo : ENNReal.ofReal (-a / (b - a)) ≠ ∞ := ENNReal.ofReal_lt_top.ne
  rw [twoPointLaw, integral_add_measure
      ((integrable_dirac_real a _).smul_measure hone)
      ((integrable_dirac_real b _).smul_measure htwo),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal h1, ENNReal.toReal_ofReal h2]
  field_simp
  ring

/-- The two-point law is supported in `[a, b]`. -/
theorem twoPointLaw_ae_mem {a b : ℝ} (hab : a < b) :
    ∀ᵐ x ∂(twoPointLaw a b), x ∈ Set.Icc a b := by
  have h1 : ∀ᵐ x ∂Measure.dirac a, x ∈ Set.Icc a b :=
    (ae_dirac_iff measurableSet_Icc).2 ⟨le_refl a, hab.le⟩
  have h2 : ∀ᵐ x ∂Measure.dirac b, x ∈ Set.Icc a b :=
    (ae_dirac_iff measurableSet_Icc).2 ⟨hab.le, le_refl b⟩
  rw [twoPointLaw, ae_add_measure_iff]
  exact ⟨Measure.ae_smul_measure h1 _, Measure.ae_smul_measure h2 _⟩

/-- The moment generating function of the two-point law at `t`, in closed form. -/
private lemma twoPointLaw_mgf {a b t : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) (hab : a < b) :
    mgf (fun x : ℝ => x) (twoPointLaw a b) t =
      b / (b - a) * Real.exp (t * a) + (-a) / (b - a) * Real.exp (t * b) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have h1 : 0 ≤ b / (b - a) := div_nonneg hb hba.le
  have h2 : 0 ≤ -a / (b - a) := div_nonneg (neg_nonneg.mpr ha) hba.le
  have hone : ENNReal.ofReal (b / (b - a)) ≠ ∞ := ENNReal.ofReal_lt_top.ne
  have htwo : ENNReal.ofReal (-a / (b - a)) ≠ ∞ := ENNReal.ofReal_lt_top.ne
  rw [mgf, twoPointLaw, integral_add_measure
      ((integrable_dirac_real a _).smul_measure hone)
      ((integrable_dirac_real b _).smul_measure htwo),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal h1, ENNReal.toReal_ofReal h2]

/-- **Scalar Hoeffding bound.**  For `a ≤ 0 ≤ b`, `a < b` and all real `t`,
`(b e^{ta} − a e^{tb})/(b−a) ≤ e^{t²(b−a)²/8}`. -/
theorem hoeffding_chord_bound {a b t : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) (hab : a < b) :
    (b * Real.exp (t * a) - a * Real.exp (t * b)) / (b - a) ≤
      Real.exp (t ^ 2 * (b - a) ^ 2 / 8) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  haveI : IsProbabilityMeasure (twoPointLaw a b) := twoPointLaw_isProbability ha hb hab
  have hbound := (hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (μ := twoPointLaw a b)
      (X := fun x : ℝ => x) (a := a) (b := b) aemeasurable_id
      (twoPointLaw_ae_mem hab) (twoPointLaw_integral_id ha hb hab)).mgf_le t
  calc (b * Real.exp (t * a) - a * Real.exp (t * b)) / (b - a)
      = mgf (fun x : ℝ => x) (twoPointLaw a b) t := by
        rw [twoPointLaw_mgf ha hb hab]
        field_simp
        ring
    _ ≤ Real.exp (t ^ 2 * (b - a) ^ 2 / 8) := by
        refine hbound.trans (le_of_eq ?_)
        congr 1
        push_cast
        rw [Real.norm_of_nonneg hba.le]
        ring

/-! ## Conditional Hoeffding

The pointwise chord inequality above, pushed through `condExp`, gives Hoeffding's
lemma in its conditional form: an almost surely bounded, conditionally centred
variable has a conditional moment generating function bounded by
`e^{t²(b−a)²/8}`. -/

/-- **Conditional Hoeffding lemma.**  If `a ≤ X ≤ b` almost surely and `X` has
conditional expectation zero given `m`, then `E[e^{tX} | m] ≤ e^{t²(b−a)²/8}`
almost surely, for every `t ≥ 0`. -/
theorem condExp_exp_le_of_mem_Icc {Ω : Type*} {m mX : MeasurableSpace Ω} (hm : m ≤ mX)
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : AEMeasurable X μ)
    {a b t : ℝ} (hb : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc a b) (hmean : μ[X | m] =ᵐ[μ] 0)
    (ht : 0 ≤ t) :
    μ[fun ω => Real.exp (t * X ω) | m] ≤ᵐ[μ]
      fun _ => Real.exp (t ^ 2 * (b - a) ^ 2 / 8) := by
  have hne : μ ≠ 0 := by
    intro h0
    have h1 : μ Set.univ = 1 := measure_univ
    rw [h0] at h1
    simp at h1
  haveI : (ae μ).NeBot := ae_neBot.mpr hne
  obtain ⟨ω₀, hω₀⟩ := hb.exists
  rcases eq_or_lt_of_le (hω₀.1.trans hω₀.2) with hab | hlt
  · subst hab
    have hXae : X =ᵐ[μ] fun _ : Ω => a := hb.mono fun ω h => le_antisymm h.2 h.1
    have hcond : μ[X | m] =ᵐ[μ] fun _ : Ω => a := by
      have h1 : μ[X | m] =ᵐ[μ] μ[fun _ : Ω => a | m] := condExp_congr_ae hXae
      rw [condExp_const hm a] at h1
      exact h1
    have ha0 : a = 0 := by
      have h2 : (fun _ : Ω => a) =ᵐ[μ] (fun _ : Ω => (0 : ℝ)) := hcond.symm.trans hmean
      exact (h2.exists).elim fun _ h => h
    have hexp : (fun ω => Real.exp (t * X ω)) =ᵐ[μ] (fun _ : Ω => (1 : ℝ)) := by
      filter_upwards [hXae] with ω hω
      rw [hω, ha0, mul_zero, Real.exp_zero]
    have hL : μ[fun ω => Real.exp (t * X ω) | m] =ᵐ[μ] fun _ : Ω => (1 : ℝ) := by
      have h1 : μ[fun ω => Real.exp (t * X ω) | m] =ᵐ[μ] μ[fun _ : Ω => (1 : ℝ) | m] :=
        condExp_congr_ae hexp
      rw [condExp_const hm (1 : ℝ)] at h1
      exact h1
    simpa using hL.le
  · have hle_a : (fun _ : Ω => a) ≤ᵐ[μ] X := hb.mono fun ω h => h.1
    have hle_b : X ≤ᵐ[μ] (fun _ : Ω => b) := hb.mono fun ω h => h.2
    have hintX : Integrable X μ := Integrable.of_mem_Icc a b hX hb
    have ha0 : a ≤ 0 := by
      have hmono : μ[fun _ : Ω => a | m] ≤ᵐ[μ] μ[X | m] :=
        condExp_mono (integrable_const a) hintX hle_a
      rw [condExp_const hm a] at hmono
      exact (Filter.EventuallyLE.trans hmono hmean.le).exists.elim fun _ h => h
    have hb0 : 0 ≤ b := by
      have hmono : μ[X | m] ≤ᵐ[μ] μ[fun _ : Ω => b | m] :=
        condExp_mono hintX (integrable_const b) hle_b
      rw [condExp_const hm b] at hmono
      exact (Filter.EventuallyLE.trans hmean.symm.le hmono).exists.elim fun _ h => h
    have hba : 0 < b - a := sub_pos.mpr hlt
    set A : ℝ := (Real.exp (t * b) - Real.exp (t * a)) / (b - a) with hA
    set B : ℝ := (b * Real.exp (t * a) - a * Real.exp (t * b)) / (b - a) with hB
    have hchord : (fun ω => Real.exp (t * X ω)) ≤ᵐ[μ] (A • X + fun _ : Ω => B) := by
      filter_upwards [hb] with ω hω
      refine (exp_le_chord hlt.le hω hba ht).trans (le_of_eq ?_)
      rw [hA, hB]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
    have hint_lin : Integrable (A • X + fun _ : Ω => B) μ :=
      (hintX.const_mul A).add (integrable_const B)
    have hmono : μ[fun ω => Real.exp (t * X ω) | m] ≤ᵐ[μ] μ[A • X + fun _ : Ω => B | m] :=
      condExp_mono (integrable_exp_mul_of_mem_Icc hX hb) hint_lin hchord
    have hlin : μ[A • X + fun _ : Ω => B | m] =ᵐ[μ] fun _ : Ω => B := by
      have h1 : Integrable (A • X) μ := hintX.const_mul A
      have h2 : Integrable (fun _ : Ω => B) μ := integrable_const B
      refine (condExp_add h1 h2 m).trans ?_
      have h3 : μ[A • X | m] =ᵐ[μ] fun _ : Ω => (0 : ℝ) := by
        refine (condExp_smul (μ := μ) A X m).trans ?_
        refine (Filter.EventuallyEq.const_smul (l := ae μ) hmean A).trans ?_
        filter_upwards with ω
        simp
      have h4 : μ[fun _ : Ω => B | m] =ᵐ[μ] fun _ : Ω => B := by
        rw [condExp_const hm B]
      filter_upwards [h3, h4] with ω h3' h4'
      simp [h3', h4']
    refine hmono.trans (hlin.le.trans ?_)
    filter_upwards with _
    rw [hB]
    exact hoeffding_chord_bound ha0 hb0 hlt

/-! ## Bounded differences (McDiarmid)

The assembly splits the last coordinate off the sample.  Writing
`Fin.cons y x` for the dataset whose first record is `y` and whose tail is `x`,
the functional `f` of `n+1` records decomposes as the mean over `y` plus a
centred increment, and the unconditional Hoeffding bound applies *pointwise in
`x`* to the increment.  Induction on `n` then multiplies the `n`-coordinate
bound by the one-coordinate bound. -/

/-- Coordinate amplitude in the "agree off one coordinate" form: the assertion
that `f` is a bounded-difference functional with constants `c`. -/
private def BoundedAmplitudeStatement {X : Type*} (n : ℕ) : Prop :=
  ∀ (f : Dataset X n → ℝ) (c : Fin n → ℝ),
    (∀ (i : Fin n) (ω ω' : Dataset X n), (∀ j, j ≠ i → ω j = ω' j) → |f ω - f ω'| ≤ c i) →
    ∃ B : ℝ, ∀ ω, |f ω| ≤ B

private lemma cons_agree {n : ℕ} {X : Type*} (y : X) {x x' : Dataset X n} {i : Fin n}
    (h : ∀ j, j ≠ i → x j = x' j) :
    ∀ j : Fin (n + 1), j ≠ i.succ →
      (Fin.cons y x : Dataset X (n + 1)) j = (Fin.cons y x' : Dataset X (n + 1)) j := by
  intro j hj
  induction j using Fin.cases with
  | zero => simp
  | succ k =>
      simp only [Fin.cons_succ]
      exact h k fun hk => hj (by rw [hk])

private lemma cons_agree_zero {n : ℕ} {X : Type*} {y y' : X} (x : Dataset X n) :
    ∀ j : Fin (n + 1), j ≠ 0 →
      (Fin.cons y x : Dataset X (n + 1)) j = (Fin.cons y' x : Dataset X (n + 1)) j := by
  intro j hj
  induction j using Fin.cases with
  | zero => exact absurd rfl hj
  | succ k => simp

private lemma cons_self {n : ℕ} {X : Type*} (ω : Dataset X (n + 1)) :
    ω = Fin.cons (ω 0) (fun i : Fin n => ω i.succ) := by
  funext j
  induction j using Fin.cases with
  | zero => simp
  | succ k => simp

/-- A bounded-difference functional on a nonempty sample space is bounded: any two
datasets differ in at most `n` coordinates, so a chain of single-coordinate
replacements bounds `f` by `|f ω₀| + Σ i, c i`. -/
private theorem exists_abs_bound_of_amplitude {X : Type*} :
    ∀ n : ℕ, BoundedAmplitudeStatement (X := X) n := by
  intro n
  induction n with
  | zero =>
      intro f c hbd
      refine ⟨|f (fun i => Fin.elim0 i)|, fun ω => ?_⟩
      rw [show ω = (fun i => Fin.elim0 i) from funext fun i => isEmptyElim i]
  | succ n ih =>
      intro f c hbd
      by_cases hne : Nonempty (Dataset X (n + 1))
      · obtain ⟨ω₀⟩ := hne
        obtain ⟨y₀⟩ : Nonempty X := ⟨ω₀ 0⟩
        have hbd' : ∀ (i : Fin n) (x x' : Dataset X n), (∀ j, j ≠ i → x j = x' j) →
            |f (Fin.cons y₀ x) - f (Fin.cons y₀ x')| ≤ c i.succ :=
          fun i x x' h => hbd i.succ (Fin.cons y₀ x) (Fin.cons y₀ x') (cons_agree y₀ h)
        obtain ⟨B, hB⟩ := ih (fun x => f (Fin.cons y₀ x)) (fun i => c i.succ) hbd'
        refine ⟨B + c 0, fun ω => ?_⟩
        have h1 : |f (Fin.cons y₀ fun i : Fin n => ω i.succ)| ≤ B :=
          hB fun i : Fin n => ω i.succ
        have h2 : |f (Fin.cons (ω 0) fun i : Fin n => ω i.succ) -
            f (Fin.cons y₀ fun i : Fin n => ω i.succ)| ≤ c 0 :=
          hbd 0 _ _ (cons_agree_zero _)
        rw [cons_self ω]
        rw [abs_le] at h1 h2 ⊢
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      · exact ⟨0, fun ω => absurd ⟨ω⟩ hne⟩

/-- The coordinate-update and "agree off one coordinate" formulations of the
bounded-difference hypothesis agree. -/
private lemma agree_of_amplitude_update {n : ℕ} {X : Type*} {f : Dataset X n → ℝ} {c : Fin n → ℝ}
    (hbd : ∀ (i : Fin n) (ω : Dataset X n) (y z : X),
      |f (Function.update ω i y) - f (Function.update ω i z)| ≤ c i) :
    ∀ (i : Fin n) (ω ω' : Dataset X n), (∀ j, j ≠ i → ω j = ω' j) → |f ω - f ω'| ≤ c i := by
  intro i ω ω' h
  have hω : ω' = Function.update ω i (ω' i) := by
    funext j
    rw [Function.update_apply]
    by_cases hj : j = i
    · rw [ite_eq_left hj, hj]
    · rw [ite_eq_right hj]; exact (h j hj).symm
  have hmain := hbd i ω (ω' i) (ω i)
  rw [show Function.update ω i (ω i) = ω from funext fun j => by
        rw [Function.update_apply]
        by_cases hj : j = i <;> simp [hj]] at hmain
  rw [← hω] at hmain
  simpa [abs_sub_comm] using hmain

/-- A measurable function of two variables is measurable in the first variable alone. -/
private lemma measurable_slice {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    {F : Y × Z → ℝ} (hF : Measurable F) (z : Z) : Measurable fun y : Y => F (y, z) :=
  hF.comp (measurable_id.prod measurable_const)

/-- The McDiarmid statement, phrased as a predicate on `n` so that induction only
has to unfold a fixed proposition. -/
private def McDiarmidStatement {X : Type*} [MeasurableSpace X] (μ : Measure X) (n : ℕ) : Prop :=
  ∀ (f : Dataset X n → ℝ), Measurable f → ∀ (c : Fin n → ℝ), (∀ i, 0 ≤ c i) →
    (∀ (i : Fin n) (ω : Dataset X n) (y z : X),
      |f (Function.update ω i y) - f (Function.update ω i z)| ≤ c i) →
    ∀ t : ℝ, 0 ≤ t →
      ∫ ω, Real.exp (t * (f ω - ∫ ω', f ω' ∂(iidLaw μ n))) ∂(iidLaw μ n) ≤
        Real.exp (t ^ 2 * ∑ i, (c i) ^ 2 / 8)

private theorem mcdiarmid_aux {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] : ∀ n, McDiarmidStatement μ n := by
  intro n
  induction n with
  | zero =>
      unfold McDiarmidStatement
      intro f hf c hc hbd t ht
      rw [iidLaw_zero]
      simp
  | succ n ih =>
      unfold McDiarmidStatement at ih ⊢
      intro f hf c hc hbd t ht
      have hagree := agree_of_amplitude_update hbd
      obtain ⟨Bf, hBf⟩ := exists_abs_bound_of_amplitude (n + 1) f c hagree
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) 0
      have hmp : MeasurePreserving (⇑e) (iidLaw μ (n + 1)) (μ.prod (iidLaw μ n)) := by
        have h := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => (μ : Measure X))
          (0 : Fin (n + 1))
        simpa [iidLaw, e] using h
      have hmpsymm : MeasurePreserving (⇑e.symm) (μ.prod (iidLaw μ n)) (iidLaw μ (n + 1)) :=
        MeasurePreserving.symm e hmp
      have hesymm : ∀ (y : X) (x : Dataset X n),
          e.symm (y, x) = (Fin.cons y x : Dataset X (n + 1)) := by
        intro y x
        rw [show e = MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) 0 from rfl]
        rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
        funext j
        rw [Fin.insertNthEquiv_apply]
        induction j using Fin.cases with
        | zero => simp
        | succ k => simp
      let Φ : X × Dataset X n → ℝ := fun p => f (e.symm p)
      let g : Dataset X n → ℝ := fun x => ∫ y, Φ (y, x) ∂μ
      set I : ℝ := ∫ ω, f ω ∂(iidLaw μ (n + 1)) with hI
      have hΦmeas : Measurable Φ := hf.comp e.symm.measurable
      have hΦbound : ∀ p : X × Dataset X n, |Φ p| ≤ Bf := fun p => hBf (e.symm p)
      have hΦint : Integrable Φ (μ.prod (iidLaw μ n)) :=
        Integrable.of_bound hΦmeas.aestronglyMeasurable Bf
          (by filter_upwards with p; exact hΦbound p)
      have hgm : Measurable g := by
        have hs : StronglyMeasurable g := hΦmeas.stronglyMeasurable.integral_prod_left
        exact hs.measurable
      have hIg : I = ∫ x, g x ∂(iidLaw μ n) := by
        rw [hI]
        refine (hmpsymm.integral_comp' f).symm.trans ?_
        exact integral_prod_symm Φ hΦint
      have hsplit : ∀ ω : Dataset X (n + 1), Real.exp (t * (f ω - I))
          = Real.exp (t * (Φ (e ω) - I)) := by
        intro ω
        rw [show Φ (e ω) = f ω from by
          dsimp only [Φ]
          rw [MeasurableEquiv.symm_apply_apply]]
      have hslice_meas : ∀ z : Dataset X n, Measurable fun y : X => Φ (y, z) :=
        fun z => measurable_slice hΦmeas z
      have hslice_int : ∀ z : Dataset X n, Integrable (fun y : X => Φ (y, z)) μ := by
        intro z
        exact Integrable.of_bound (hslice_meas z).aestronglyMeasurable Bf
          (by filter_upwards with y; exact hΦbound (y, z))
      have hexpint : Integrable (fun p : X × Dataset X n => Real.exp (t * (Φ p - I)))
          (μ.prod (iidLaw μ n)) := by
        refine Integrable.of_bound ?_ (Real.exp (t * (Bf + |I|))) ?_
        · exact (((hΦmeas.sub_const I).const_mul t).exp).aestronglyMeasurable
        · filter_upwards with p
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
          have hp : |Φ p| ≤ Bf := hΦbound p
          rw [abs_le] at hp
          exact mul_le_mul_of_nonneg_left (by linarith [hp.2, neg_le_abs I]) ht
      have hLHS : ∫ ω, Real.exp (t * (f ω - I)) ∂(iidLaw μ (n + 1))
          = ∫ x, ∫ y, Real.exp (t * (Φ (y, x) - I)) ∂μ ∂(iidLaw μ n) := by
        refine (integral_congr_ae (Filter.Eventually.of_forall hsplit)).trans ?_
        refine (hmp.integral_comp'
          (fun p : X × Dataset X n => Real.exp (t * (Φ p - I)))).trans ?_
        exact integral_prod_symm _ hexpint
      have hinner : ∀ x : Dataset X n,
          ∫ y, Real.exp (t * (Φ (y, x) - g x)) ∂μ ≤ Real.exp (t ^ 2 * (c 0) ^ 2 / 8) := by
        haveI : Nonempty X := nonempty_of_isProbabilityMeasure μ
        intro x
        have hbd_x : ∀ y z : X, |Φ (y, x) - Φ (z, x)| ≤ c 0 := by
          intro y z
          show |f (e.symm (y, x)) - f (e.symm (z, x))| ≤ c 0
          rw [hesymm y x, hesymm z x]
          exact hagree 0 _ _ (cons_agree_zero x)
        have hmemmeas : AEMeasurable (fun y : X => Φ (y, x)) μ := (hslice_meas x).aemeasurable
        set m : ℝ := sInf (Set.range fun y : X => Φ (y, x)) with hm
        set M : ℝ := sSup (Set.range fun y : X => Φ (y, x)) with hM
        have hbddA : BddAbove (Set.range fun y : X => Φ (y, x)) :=
          ⟨Φ (Classical.choice ‹Nonempty X›, x) + c 0, by
            rintro _ ⟨y, rfl⟩
            have h := hbd_x y (Classical.choice ‹Nonempty X›)
            rw [abs_le] at h
            linarith [h.2]⟩
        have hbddB : BddBelow (Set.range fun y : X => Φ (y, x)) :=
          ⟨Φ (Classical.choice ‹Nonempty X›, x) - c 0, by
            rintro _ ⟨y, rfl⟩
            have h := hbd_x y (Classical.choice ‹Nonempty X›)
            rw [abs_le] at h
            linarith [h.1]⟩
        have hmem : ∀ y : X, Φ (y, x) ∈ Set.Icc m M := fun y =>
          ⟨csInf_le hbddB ⟨y, rfl⟩, le_csSup hbddA ⟨y, rfl⟩⟩
        have hMmn : 0 ≤ M - m := by
          have h1 : m ≤ Φ (Classical.choice ‹Nonempty X›, x) :=
            csInf_le hbddB ⟨_, rfl⟩
          have h2 : Φ (Classical.choice ‹Nonempty X›, x) ≤ M :=
            le_csSup hbddA ⟨_, rfl⟩
          linarith
        have hwidth : M - m ≤ c 0 := by
          have hMle : M ≤ m + c 0 := by
            refine csSup_le (⟨Φ (Classical.choice ‹Nonempty X›, x),
              Classical.choice ‹Nonempty X›, rfl⟩ : (Set.range fun y : X => Φ (y, x)).Nonempty) ?_
            rintro _ ⟨y, rfl⟩
            have hsub : Φ (y, x) - c 0 ≤ m := by
              refine le_csInf (⟨Φ (Classical.choice ‹Nonempty X›, x),
                Classical.choice ‹Nonempty X›, rfl⟩ :
                  (Set.range fun y : X => Φ (y, x)).Nonempty) ?_
              rintro _ ⟨z, rfl⟩
              have h := hbd_x y z
              rw [abs_le] at h
              linarith [h.2]
            linarith
          linarith
        have hsub := hasSubgaussianMGF_of_mem_Icc (μ := μ)
          (X := fun y : X => Φ (y, x)) (a := m) (b := M) hmemmeas
          (by filter_upwards with y; exact hmem y)
        refine (hsub.mgf_le t).trans (Real.exp_le_exp.mpr ?_)
        have hpar : (↑((‖M - m‖₊ / 2 : ℝ≥0) ^ 2) : ℝ) = ((M - m) / 2) ^ 2 := by
          push_cast
          rw [Real.norm_of_nonneg hMmn]
        rw [hpar]
        have hc0 : 0 ≤ c 0 := hc 0
        have hA : (M - m) ^ 2 ≤ (c 0) ^ 2 := by nlinarith [hMmn, hwidth, hc0]
        nlinarith [hA, sq_nonneg t, ht, hMmn, hc0]
      have hpoint : ∀ x : Dataset X n,
          ∫ y, Real.exp (t * (Φ (y, x) - I)) ∂μ ≤
            Real.exp (t ^ 2 * (c 0) ^ 2 / 8) * Real.exp (t * (g x - I)) := by
        intro x
        have hfun : (fun y : X => Real.exp (t * (Φ (y, x) - I)))
            = fun y : X => Real.exp (t * (Φ (y, x) - g x)) * Real.exp (t * (g x - I)) := by
          funext y
          rw [← Real.exp_add]
          ring_nf
        rw [hfun, integral_mul_const]
        exact mul_le_mul_of_nonneg_right (hinner x) (Real.exp_nonneg _)
      have hgbound : ∀ x : Dataset X n, |g x| ≤ Bf := by
        intro x
        have h1 : Integrable (fun y : X => Φ (y, x)) μ := hslice_int x
        refine abs_integral_le_integral_abs.trans ?_
        refine (integral_mono h1.abs (integrable_const Bf) fun y => hΦbound (y, x)).trans ?_
        rw [integral_const]
        simp [Measure.real]
      have houter : ∫ x, Real.exp (t * (g x - I)) ∂(iidLaw μ n) ≤
          Real.exp (t ^ 2 * ∑ i : Fin n, (c i.succ) ^ 2 / 8) := by
        have hgamp : ∀ (i : Fin n) (ω : Dataset X n) (y z : X),
            |g (Function.update ω i y) - g (Function.update ω i z)| ≤ c i.succ := by
          intro i ω y z
          have hpt : ∀ y' : X, |Φ (y', Function.update ω i y) - Φ (y', Function.update ω i z)|
              ≤ c i.succ := by
            intro y'
            show |f (e.symm (y', Function.update ω i y)) -
                f (e.symm (y', Function.update ω i z))| ≤ c i.succ
            rw [hesymm y' (Function.update ω i y), hesymm y' (Function.update ω i z)]
            exact hagree i.succ _ _ (cons_agree y' fun j hj => by
              simp [hj])
          have hint1 : Integrable (fun y' : X => Φ (y', Function.update ω i y)) μ :=
            hslice_int (Function.update ω i y)
          have hint2 : Integrable (fun y' : X => Φ (y', Function.update ω i z)) μ :=
            hslice_int (Function.update ω i z)
          have hbnd : |∫ y', (Φ (y', Function.update ω i y) -
              Φ (y', Function.update ω i z)) ∂μ| ≤ c i.succ := by
            refine abs_integral_le_integral_abs.trans ?_
            refine (integral_mono (hint1.sub hint2).abs (integrable_const (c i.succ))
              fun y' => ?_).trans ?_
            · exact hpt y'
            · rw [integral_const]
              simp [Measure.real]
          show |g (Function.update ω i y) - g (Function.update ω i z)| ≤ c i.succ
          rw [show g (Function.update ω i y) = ∫ y', Φ (y', Function.update ω i y) ∂μ from rfl,
            show g (Function.update ω i z) = ∫ y', Φ (y', Function.update ω i z) ∂μ from rfl,
            ← integral_sub hint1 hint2]
          exact hbnd
        have := ih g hgm (fun i : Fin n => c i.succ) (fun i => hc i.succ) hgamp t ht
        rw [hIg]
        exact this
      have hf' : Integrable (fun x : Dataset X n =>
          Real.exp (t ^ 2 * (c 0) ^ 2 / 8) * Real.exp (t * (g x - I))) (iidLaw μ n) := by
        refine Integrable.of_bound ?_ (Real.exp (t ^ 2 * (c 0) ^ 2 / 8) * Real.exp (t * (Bf + |I|))) ?_
        · exact ((measurable_const.mul ((hgm.sub_const I).const_mul t).exp)).aestronglyMeasurable
        · filter_upwards with x
          have hx : |g x| ≤ Bf := hgbound x
          rw [abs_le] at hx
          have hge : Real.exp (t * (g x - I)) ≤ Real.exp (t * (Bf + |I|)) := by
            rw [Real.exp_le_exp]
            nlinarith [hx.2, neg_le_abs I, ht]
          have hcst : 0 ≤ Real.exp (t ^ 2 * (c 0) ^ 2 / 8) := Real.exp_nonneg _
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hcst, abs_of_nonneg (Real.exp_nonneg _)]
          exact mul_le_mul_of_nonneg_left hge hcst
      rw [hLHS]
      calc ∫ x, ∫ y, Real.exp (t * (Φ (y, x) - I)) ∂μ ∂(iidLaw μ n)
          ≤ ∫ x, Real.exp (t ^ 2 * (c 0) ^ 2 / 8) * Real.exp (t * (g x - I))
              ∂(iidLaw μ n) := by
            refine integral_mono_of_nonneg ?_ hf' ?_
            · exact Filter.Eventually.of_forall fun x => integral_nonneg fun y => Real.exp_nonneg _
            · exact Filter.Eventually.of_forall hpoint
        _ = Real.exp (t ^ 2 * (c 0) ^ 2 / 8) *
              ∫ x, Real.exp (t * (g x - I)) ∂(iidLaw μ n) := by
            rw [integral_const_mul]
        _ ≤ Real.exp (t ^ 2 * (c 0) ^ 2 / 8) *
              Real.exp (t ^ 2 * ∑ i : Fin n, (c i.succ) ^ 2 / 8) :=
            mul_le_mul_of_nonneg_left houter (Real.exp_nonneg _)
        _ = Real.exp (t ^ 2 * ∑ i : Fin (n + 1), (c i) ^ 2 / 8) := by
            rw [← Real.exp_add]
            congr 1
            rw [Fin.sum_univ_succ]
            ring

/-- **McDiarmid's bounded-difference inequality.**  If `f` is a bounded-difference
functional of an iid sample with coordinate amplitudes `c`, then for every
`t ≥ 0` the moment generating function of `f − E f` is bounded by
`exp (t² Σ i, (c i)² / 8)`. -/
theorem mcdiarmid {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {n : ℕ} (f : Dataset X n → ℝ) (hf : Measurable f) (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hbd : ∀ (i : Fin n) (ω : Dataset X n) (y z : X),
      |f (Function.update ω i y) - f (Function.update ω i z)| ≤ c i)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, Real.exp (t * (f ω - ∫ ω', f ω' ∂(iidLaw μ n))) ∂(iidLaw μ n) ≤
      Real.exp (t ^ 2 * ∑ i, (c i) ^ 2 / 8) :=
  mcdiarmid_aux μ n f hf c hc hbd t ht

end FormalDP
