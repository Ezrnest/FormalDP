import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import FormalDP.Probability.PublicTranscript
import FormalDP.Statistics.Scores.Moments.SecondMoment
import FormalDP.Statistics.Scores.Conditional

/-!
# Projection of independent client scores

In `cor:matrix-score-decomposition` the observations from different clients
are independent before conditioning and their posterior factors on rectangles.
Both properties matter. Rectangles suffice even for unbounded L² scores.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
namespace FormalDP
namespace PublicTranscript

variable {Ω ι : Type*} {F H : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω}

section Finite
variable [IsFiniteMeasure μ]

private theorem indicatorLp {A : Set Ω} (h : MeasurableSet A) :
    MemLp (eventIndicator A) 2 μ :=
  (memLp_const (1 : ℝ)).indicator h.nullMeasurableSet

private theorem extend_tests (hH : H ≤ mΩ)
    {u v f : Ω → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ)
    (hf : MemLp f 2 μ) (hfm : AEStronglyMeasurable[H] f μ)
    (h : ∀ A, MeasurableSet[H] A →
      (∫ x, u x * eventIndicator A x ∂μ) = ∫ x, v x * eventIndicator A x ∂μ) :
    (∫ x, u x * f x ∂μ) = ∫ x, v x * f x ∂μ := by
  have he : μ[u | H] =ᵐ[μ] μ[v | H] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hH (hv.integrable (by norm_num))
      (fun _ _ _ => integrable_condExp.integrableOn) ?_ stronglyMeasurable_condExp.aestronglyMeasurable
    intro A hA _
    rw [setIntegral_condExp hH (hu.integrable (by norm_num)) hA]
    have aux (w : Ω → ℝ) : (∫ x, w x * eventIndicator A x ∂μ) = ∫ x in A, w x ∂μ := by
      rw [← integral_indicator (hH _ hA)]
      apply integral_congr_ae
      filter_upwards [] with x
      by_cases hx : x ∈ A <;> simp [eventIndicator, hx]
    rw [← aux u, ← aux v, h A hA]
  rw [← integral_condExp_pairing hH hu hf hfm, ← integral_condExp_pairing hH hv hf hfm]
  exact integral_congr_ae (he.mul (Filter.EventuallyEq.rfl))

private theorem extend_projected (hF : F ≤ mΩ) (hH : H ≤ mΩ)
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hgm : AEStronglyMeasurable[H] g μ)
    (h : ∀ B, MeasurableSet[H] B →
      (∫ x, μ[f | F] x * μ[eventIndicator B | F] x ∂μ) =
      ∫ x, f x * eventIndicator B x ∂μ) :
    (∫ x, μ[f | F] x * μ[g | F] x ∂μ) = ∫ x, f x * g x ∂μ := by
  have aux {w : Ω → ℝ} (hw : MemLp w 2 μ) :
      (∫ x, μ[f | F] x * μ[w | F] x ∂μ) = ∫ x, μ[f | F] x * w x ∂μ := by
    simpa only [mul_comm] using integral_condExp_pairing hF hw (hf.condExp (m := F) (by norm_num))
      stronglyMeasurable_condExp.aestronglyMeasurable
  rw [aux hg]
  apply extend_tests hH (hf.condExp (m := F) (by norm_num)) hf hg hgm
  intro B hB
  rw [← aux (indicatorLp (hH _ hB)), h B hB]

variable [Fintype ι] {S : ι → MeasurableSpace Ω}

private theorem projected_events (hF : F ≤ mΩ) (hp : PosteriorFactors μ F S)
    {i j : ι} (hij : i ≠ j) {A B : Set Ω} (hA : MeasurableSet[S i] A)
    (hB : MeasurableSet[S j] B) :
    (∫ x, μ[eventIndicator A | F] x * μ[eventIndicator B | F] x ∂μ) =
      ∫ x, eventIndicator A x * eventIndicator B x ∂μ := by
  classical
  let D (k : ι) := if k = i then A else if k = j then B else Set.univ
  have hD (k : ι) : MeasurableSet[S k] (D k) := by
    by_cases hki : k = i
    · subst k; simpa [D] using hA
    by_cases hkj : k = j
    · subst k; simpa [D, hij.symm] using hB
    simp [D, hki, hkj]
  have hAB : eventIndicator (⋂ k, D k) = fun x => eventIndicator A x * eventIndicator B x := by
    have hset : (⋂ k, D k) = A ∩ B := by
      ext x
      simp only [Set.mem_iInter, Set.mem_inter_iff]
      constructor
      · intro h
        exact ⟨by simpa [D] using h i, by simpa [D, hij.symm] using h j⟩
      · rintro ⟨ha,hb⟩ k
        unfold D
        split_ifs <;> simp [ha,hb]
    rw [hset]
    funext x
    by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> simp [eventIndicator, ha, hb]
  have he (x : Ω) (k : ι) : μ[eventIndicator (D k) | F] x =
      (if k = i then μ[eventIndicator A | F] x else 1) *
      (if k = j then μ[eventIndicator B | F] x else 1) := by
    have hu : μ[eventIndicator Set.univ | F] = fun _ => (1 : ℝ) := by
      simpa [eventIndicator, Pi.one_def] using condExp_const (μ := μ) hF (1 : ℝ)
    by_cases hi : k = i
    · subst k; simp [D,hij]
    by_cases hj : k = j
    · subst k; simp [D,hij.symm]
    simp only [D, ite_eq_right hi, ite_eq_right hj, hu, one_mul]
  rw [← hAB, ← integral_condExp (f := eventIndicator (⋂ k, D k)) hF]
  apply integral_congr_ae
  filter_upwards [hp D hD] with x hx
  rw [hx]
  simp only [he, Finset.prod_mul_distrib]
  simp

/-- Pairwise mixed moments survive projection whenever the posterior factors.
Only the two specified coordinates need to be square integrable. -/
theorem PosteriorFactors.projected_pairing (hp : PosteriorFactors μ F S) (hF : F ≤ mΩ)
    (hS : ∀ i, S i ≤ mΩ) {i j : ι} (hij : i ≠ j)
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hfm : AEStronglyMeasurable[S i] f μ) (hgm : AEStronglyMeasurable[S j] g μ) :
    (∫ x, μ[f | F] x * μ[g | F] x ∂μ) = ∫ x, f x * g x ∂μ := by
  apply extend_projected hF (hS j) hf hg hgm
  intro B hB
  have h := extend_projected hF (hS i) (indicatorLp (hS j _ hB)) hf hfm
    (fun A hA => projected_events hF hp hij.symm hB hA)
  simpa only [mul_comm] using h

/-- Conditioning on the full observation already includes the knowledge
of whether a public event occurred. No normalization is needed. -/
theorem PosteriorFactors.restrict (hp : PosteriorFactors μ F S) (hF : F ≤ mΩ)
    (hS : ∀ i, S i ≤ mΩ) {A : Set Ω} (hA : MeasurableSet[F] A) :
    PosteriorFactors (μ.restrict A) F S := by
  intro B hB
  have hm (i : ι) := hS i _ (hB i)
  have he (E : Set Ω) (hE : MeasurableSet E) :=
    condExp_restrict_ae_eq_restrict hF hA ((indicatorLp (μ := μ) hE).integrable (by norm_num))
  refine (he _ (MeasurableSet.iInter hm)).trans (Filter.EventuallyEq.trans (ae_restrict_of_ae (hp B hB)) ?_)
  filter_upwards [ae_all_iff.2 (fun i => he (B i) (hm i))] with z hz
  exact Finset.prod_congr rfl fun i _ => (hz i).symm

/-- Factor mixed conditional moments for unbounded square-integrable
local functions. This is the conditional identity used before integrating
the off-diagonal terms in Corollary A.4. -/
theorem PosteriorFactors.condExp_mul (hp : PosteriorFactors μ F S) (hF : F ≤ mΩ)
    (hS : ∀ i, S i ≤ mΩ) {i j : ι} (hij : i ≠ j)
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hfm : AEStronglyMeasurable[S i] f μ) (hgm : AEStronglyMeasurable[S j] g μ) :
    μ[(fun x => f x * g x) | F] =ᵐ[μ] fun x => μ[f | F] x * μ[g | F] x := by
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hF (integrable_product_of_memLp_two hf hg)
    (fun _ _ _ => (integrable_product_of_memLp_two (hf.condExp (m := F) (by norm_num))
      (hg.condExp (m := F) (by norm_num))).integrableOn) ?_
    (stronglyMeasurable_condExp.fun_mul stronglyMeasurable_condExp).aestronglyMeasurable
  intro A hA _
  refine Eq.trans ?_ ((hp.restrict hF hS hA).projected_pairing hF hS hij
    (hf.restrict A) (hg.restrict A) hfm.restrict hgm.restrict)
  exact integral_congr_ae
    (((condExp_restrict_ae_eq_restrict hF hA (hf.integrable (by norm_num))).symm).mul
      (condExp_restrict_ae_eq_restrict hF hA (hg.integrable (by norm_num))).symm)

end Finite

variable [IsProbabilityMeasure μ] [Fintype ι] {S : ι → MeasurableSpace Ω} {p : ℕ}

/-- The two directional components of distinct site scores still factor
conditionally. No independence before observation is used in this step. -/
theorem PosteriorFactors.projected_score_product (hp : PosteriorFactors μ F S)
    (hF : F ≤ mΩ) (hS : ∀ i, S i ≤ mΩ)
    (s : ι → Score μ p) (hm : ∀ i, AEStronglyMeasurable[S i] (s i).toFun μ)
    {i j : ι} (hij : i ≠ j) (a b : E p) :
    μ[(fun x => ⟪(s i).toFun x, a⟫ * ⟪(s j).toFun x, b⟫) | F] =ᵐ[μ]
      fun x => ⟪μ[(s i).toFun | F] x, a⟫ * ⟪μ[(s j).toFun | F] x, b⟫ := by
  refine (hp.condExp_mul hF hS hij ((s i).memLp.inner_const a) ((s j).memLp.inner_const b)
    (hm i).inner_const (hm j).inner_const).trans ?_
  exact ((conditionalVector_inner (m := F) (s i).memLp a).mul
    (conditionalVector_inner (m := F) (s j).memLp b)).symm

/-- Distinct centered site scores have zero projected cross moment in every
pair of directions, including at a singular Fisher matrix. -/
theorem PosteriorFactors.projected_score_orthogonal (hp : PosteriorFactors μ F S)
    (hF : F ≤ mΩ) (hS : ∀ i, S i ≤ mΩ) (hind : iIndep S μ)
    (s : ι → Score μ p) (hm : ∀ i, AEStronglyMeasurable[S i] (s i).toFun μ)
    {i j : ι} (hij : i ≠ j) (a b : E p) :
    (∫ x, ⟪μ[(s i).toFun | F] x, a⟫ * ⟪μ[(s j).toFun | F] x, b⟫ ∂μ) = 0 := by
  let f (x : Ω) := ⟪(s i).toFun x, a⟫
  let g (x : Ω) := ⟪(s j).toFun x, b⟫
  have hf : MemLp f 2 μ := (s i).memLp.inner_const a
  have hg : MemLp g 2 μ := (s j).memLp.inner_const b
  have hfm : AEStronglyMeasurable[S i] f μ := (hm i).inner_const
  have hgm : AEStronglyMeasurable[S j] g μ := (hm j).inner_const
  have hzero : μ[f | S j] =ᵐ[μ] fun _ => 0 := by
    refine (condExp_congr_ae hfm.ae_eq_mk).trans ?_
    have h := condExp_indep_eq (hS i) (hS j) hfm.stronglyMeasurable_mk (hind.indep hij)
    rw [← integral_congr_ae hfm.ae_eq_mk, show (∫ x, f x ∂μ) = 0 from score_mean_inner (s i) a] at h
    exact h
  calc
    _ = ∫ x, μ[f | F] x * μ[g | F] x ∂μ := by
      exact integral_congr_ae ((conditionalVector_inner (m := F) (s i).memLp a).mul
        (conditionalVector_inner (m := F) (s j).memLp b))
    _ = ∫ x, f x * g x ∂μ := hp.projected_pairing hF hS hij hf hg hfm hgm
    _ = ∫ x, μ[f | S j] x * g x ∂μ := (integral_condExp_pairing (hS j) hf hg hgm).symm
    _ = 0 := by
      refine (integral_congr_ae (g := fun _ => (0 : ℝ)) ?_).trans (by simp)
      filter_upwards [hzero] with x hx
      simp [hx]

/-- Matrix score decomposition in `cor:matrix-score-decomposition`. Projection
onto a factored posterior makes the information additive across clients. -/
theorem PosteriorFactors.secondMoment_condExp_sum (hp : PosteriorFactors μ F S)
    (hF : F ≤ mΩ) (hS : ∀ i, S i ≤ mΩ) (hind : iIndep S μ)
    (s : ι → Score μ p) (hm : ∀ i, AEStronglyMeasurable[S i] (s i).toFun μ) :
    secondMoment (μ[(fun x => ∑ i, (s i).toFun x) | F])
      ((memLp_finsetSum Finset.univ (fun i _ => (s i).memLp)).condExp (by norm_num)) =
      ∑ i, secondMoment (μ[(s i).toFun | F]) ((s i).memLp.condExp (m := F) (by norm_num)) := by
  classical
  let u (i : ι) := μ[(s i).toFun | F]
  have hu (i : ι) : MemLp (u i) 2 μ := ((s i).memLp.condExp (m := F) (by norm_num))
  have hs : MemLp (fun x => ∑ i, u i x) 2 μ := memLp_finsetSum _ (fun i _ => hu i)
  have he : μ[(fun x => ∑ i, (s i).toFun x) | F] =ᵐ[μ] fun x => ∑ i, u i x := by
    simpa only [u, ← Finset.sum_apply] using
      (condExp_finsetSum (s := Finset.univ) (f := fun i => (s i).toFun)
        (fun i _ => (s i).memLp.integrable (by norm_num)) F)
  rw [secondMoment_congr_ae _ hs he]
  apply ContinuousLinearMap.ext
  intro b
  apply ext_inner_left ℝ
  intro a
  change ⟪a, secondMoment _ hs b⟫ = ⟪a, (∑ i, secondMoment (u i) (hu i)) b⟫
  have hi (i j : ι) : Integrable (fun x => ⟪u i x, a⟫ * ⟪u j x, b⟫) μ :=
    integrable_product_of_memLp_two ((hu i).inner_const a) ((hu j).inner_const b)
  rw [secondMoment_bilinear, sum_apply, inner_sum]
  simp only [sum_inner, Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hi i j), Finset.sum_eq_single i,
    secondMoment_bilinear]
  · intro j _ hji
    exact hp.projected_score_orthogonal hF hS hind s hm (Ne.symm hji) a b
  · simp

end PublicTranscript
end FormalDP
end
