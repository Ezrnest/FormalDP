import FormalDP.Probability.ConditionalMoments
import FormalDP.Statistics.Scores.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.Probability.Kernel.Composition.MeasureComp
import FormalDP.Probability.IID
import Mathlib.Probability.Moments.Variance

/-!
# Statistics / Scores / Conditional

Conditioning a score on a channel output yields a contraction of Fisher information.
-/

section

/-! Fixed-distribution part of `eq:output-cond-score` and `lem:markov-dqm`.
Conditioning preserves the centered L² score interface and contracts Fisher information.
No assertion of DQM or factorization through an output map is made here. -/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace FormalDP
variable {X : Type*} {m m₁ m₂ m₀ : MeasurableSpace X} {μ : Measure X}
  [IsProbabilityMeasure μ] {p : ℕ}

/-- The conditional score on the original probability space. -/
def conditionalScore (s : Score μ p) (hm : m ≤ m₀) :
    Score μ p where
  toFun := μ[s.toFun | m]
  memLp := s.memLp.condExp (by norm_num)
  centered := (integral_condExp hm).trans s.centered

theorem conditionalScore_stronglyMeasurable (s : Score μ p)
    (hm : m ≤ m₀) :
    StronglyMeasurable[m] (conditionalScore s hm).toFun :=
  stronglyMeasurable_condExp

/-- Conditioning commutes with every score direction, including zero directions. -/
theorem conditionalScore_inner (s : Score μ p)
    (hm : m ≤ m₀) (h : E p) :
    (fun x => ⟪(conditionalScore s hm).toFun x, h⟫) =ᵐ[μ]
      μ[(fun x => ⟪s.toFun x, h⟫) | m] := by
  simpa only [conditionalScore, Function.comp_def, innerSL_apply_apply,
    real_inner_comm h] using
    (innerSL ℝ h).comp_condExp_comm (s.memLp.integrable (by norm_num))

theorem conditionalScore_fisher_quadratic_le (s : Score μ p)
    (hm : m ≤ m₀) (h : E p) :
    ⟪h, fisherInformation (conditionalScore s hm) h⟫ ≤
      ⟪h, fisherInformation s h⟫ := by
  rw [fisherInformation_quadratic, fisherInformation_quadratic]
  calc
    _ = ∫ x, (μ[(fun x => ⟪s.toFun x, h⟫) | m] x) ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [conditionalScore_inner s hm h] with x hx
      rw [hx]
    _ ≤ _ := integral_condExp_sq_le hm (s.memLp.inner_const h)

/-- Fisher information cannot increase under conditioning. -/
theorem conditionalScore_fisher_le (s : Score μ p)
    (hm : m ≤ m₀) :
    LoewnerLE (fisherInformation (conditionalScore s hm)) (fisherInformation s) := by
  refine ⟨?_, fun h => ?_⟩
  · simp [fisherInformation_selfAdjoint]
  · change 0 ≤ ⟪h, fisherInformation s h - fisherInformation (conditionalScore s hm) h⟫
    rw [inner_sub_right, sub_nonneg]
    exact conditionalScore_fisher_quadratic_le s hm h

/-- Nested observations obey the conditional-score tower property. -/
theorem conditionalScore_tower (s : Score μ p)
    (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m₀) :
    (conditionalScore (conditionalScore s hm₂) (hm₁₂.trans hm₂)).toFun =ᵐ[μ]
      (conditionalScore s (hm₁₂.trans hm₂)).toFun :=
  condExp_condExp_of_le hm₁₂ hm₂

end FormalDP
end

end

section

/-! Output-space realization of the fixed-distribution identity `eq:output-cond-score`.
DQM preservation and identification with a model derivative remain separate. -/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace FormalDP
variable {X Y : Type*} [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
  {μ : Measure X} [IsProbabilityMeasure μ] {p : ℕ}

/-- A conditional score has a strongly measurable realization on the observation space. -/
theorem exists_observedScore (s : Score μ p) {T : X → Y} (hT : Measurable T) :
    ∃ t : Score (μ.map T) p, StronglyMeasurable t.toFun ∧
      t.toFun ∘ T = (conditionalScore s hT.comap_le).toFun := by
  obtain ⟨g, hg, heq⟩ :=
    (conditionalScore_stronglyMeasurable s hT.comap_le).exists_eq_measurable_comp
  have hLp : MemLp g 2 (μ.map T) :=
    (memLp_map_measure_iff hg.aestronglyMeasurable hT.aemeasurable).mpr
      (heq ▸ (conditionalScore s hT.comap_le).memLp)
  have hcenter : ∫ y, g y ∂μ.map T = 0 := by
    rw [integral_map hT.aemeasurable hg.aestronglyMeasurable]
    change (∫ x, (g ∘ T) x ∂μ) = 0
    rw [← heq]
    exact (conditionalScore s hT.comap_le).centered
  exact ⟨⟨g, hLp, hcenter⟩, hg, heq.symm⟩

/-- Choose an output-space representative; statements involving its pullback are canonical. -/
def observedScore (s : Score μ p) {T : X → Y} (hT : Measurable T) :
    Score (μ.map T) p := (exists_observedScore s hT).choose

theorem observedScore_stronglyMeasurable (s : Score μ p)
    {T : X → Y} (hT : Measurable T) : StronglyMeasurable (observedScore s hT).toFun :=
  (exists_observedScore s hT).choose_spec.1

theorem observedScore_comp (s : Score μ p) {T : X → Y} (hT : Measurable T) :
    (observedScore s hT).toFun ∘ T = (conditionalScore s hT.comap_le).toFun :=
  (exists_observedScore s hT).choose_spec.2

/-- Output-distribution Fisher agrees direction by direction with the conditional score. -/
theorem observedScore_fisher_quadratic (s : Score μ p)
    {T : X → Y} (hT : Measurable T) (h : E p) :
    ⟪h, fisherInformation (observedScore s hT) h⟫ =
      ⟪h, fisherInformation (conditionalScore s hT.comap_le) h⟫ := by
  rw [fisherInformation_quadratic, fisherInformation_quadratic,
    integral_map hT.aemeasurable
      (((observedScore_stronglyMeasurable s hT).inner (𝕜 := ℝ) (stronglyMeasurable_const (b := h))).fun_pow 2).aestronglyMeasurable]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    exact congrArg (fun v : E p => ⟪v, h⟫ ^ 2) (congrFun (observedScore_comp s hT) x)

/-- Fisher contraction is now expressed on the actual output distribution. -/
theorem observedScore_fisher_le (s : Score μ p) {T : X → Y} (hT : Measurable T) :
    LoewnerLE (fisherInformation (observedScore s hT)) (fisherInformation s) := by
  refine ⟨?_, fun h => ?_⟩
  · simp [fisherInformation_selfAdjoint]
  · change 0 ≤ ⟪h, fisherInformation s h - fisherInformation (observedScore s hT) h⟫
    rw [inner_sub_right, sub_nonneg, observedScore_fisher_quadratic]
    exact conditionalScore_fisher_quadratic_le s hT.comap_le h

/-- Any strongly measurable version with the same conditional pullback agrees output-a.e. -/
theorem observedScore_unique (s : Score μ p) {T : X → Y} (hT : Measurable T)
    (t : Score (μ.map T) p) (ht : StronglyMeasurable t.toFun)
    (heq : t.toFun ∘ T =ᵐ[μ] (conditionalScore s hT.comap_le).toFun) :
    t.toFun =ᵐ[μ.map T] (observedScore s hT).toFun := by
  apply (ae_map_iff hT.aemeasurable
    (measurableSet_eq_fun ht.measurable (observedScore_stronglyMeasurable s hT).measurable)).mpr
  filter_upwards [heq] with x hx
  exact hx.trans (congrFun (observedScore_comp s hT) x).symm

/-- An exact measurable coarsening with an almost-everywhere measurable inverse
preserves the conditional score. Null labels may be merged globally without
changing the statistical information under the reference law. -/
theorem conditionalScore_eq_of_observation_equiv_ae {C D : Type*}
    [MeasurableSpace C] [MeasurableSpace D] (s : Score μ p)
    {f : X → C} {g : X → D} (hf : Measurable f) (hg : Measurable g)
    {r : C → D} {t : D → C} (hr : Measurable r) (ht : Measurable t)
    (hgf : g = r ∘ f) (hfg : f =ᵐ[μ] t ∘ g) :
    (conditionalScore s hg.comap_le).toFun =ᵐ[μ]
      (conditionalScore s hf.comap_le).toFun := by
  have hle := MeasurableSpace.comap_le_comap_of_eq_comp r hr hgf
  have he : (conditionalScore s hf.comap_le).toFun =ᵐ[μ]
      (observedScore s hf).toFun ∘ t ∘ g := by
    rw [← observedScore_comp s hf]
    filter_upwards [hfg] with x hx
    exact congrArg (observedScore s hf).toFun hx
  have hgm : Measurable[MeasurableSpace.comap g inferInstance] g :=
    measurable_iff_comap_le.mpr le_rfl
  have hsm : StronglyMeasurable[MeasurableSpace.comap g inferInstance]
      ((observedScore s hf).toFun ∘ t ∘ g) :=
    (observedScore_stronglyMeasurable s hf).comp_measurable (ht.comp hgm)
  have hfix := condExp_of_aestronglyMeasurable' hg.comap_le
    (hsm.aestronglyMeasurable.congr he.symm)
    ((conditionalScore s hf.comap_le).memLp.integrable (by norm_num))
  exact (conditionalScore_tower s hle hf.comap_le).symm.trans hfix

end FormalDP
end

end

section

/-! Fixed-distribution Markov-kernel score representation for `eq:output-cond-score`.
The model-level DQM derivative identification is not asserted. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
namespace FormalDP
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} [IsProbabilityMeasure μ] {p : ℕ}

/-- Adjoining kernel randomization leaves the input score centered and in L². -/
def jointScore (s : Score μ p) (K : Kernel X Y) [IsMarkovKernel K] :
    Score (μ ⊗ₘ K) p where
  toFun := s.toFun ∘ Prod.fst
  memLp := s.memLp.comp_measurePreserving
    ⟨measurable_fst, Measure.fst_compProd μ K⟩
  centered := by
    have hi := integral_map (μ := μ ⊗ₘ K) measurable_fst.aemeasurable
      (by rw [← Measure.fst, Measure.fst_compProd]; exact s.memLp.aestronglyMeasurable)
    rw [← Measure.fst, Measure.fst_compProd] at hi
    exact hi.symm.trans s.centered

theorem jointScore_fisher_quadratic (s : Score μ p) (K : Kernel X Y)
    [IsMarkovKernel K] (h : E p) :
    ⟪h, fisherInformation (jointScore s K) h⟫ = ⟪h, fisherInformation s h⟫ := by
  rw [fisherInformation_quadratic, fisherInformation_quadratic]
  have hi := integral_map (μ := μ ⊗ₘ K) measurable_fst.aemeasurable
    (by rw [← Measure.fst, Measure.fst_compProd]; exact
      (s.memLp.inner_const h).integrable_sq.aestronglyMeasurable)
  rw [← Measure.fst, Measure.fst_compProd] at hi
  exact hi.symm

/-- A strongly measurable output score for every Markov kernel. -/
theorem exists_kernelScore (s : Score μ p) (K : Kernel X Y) [IsMarkovKernel K] :
    ∃ t : Score (K ∘ₘ μ) p, StronglyMeasurable t.toFun ∧
      t.toFun ∘ Prod.snd =
        (conditionalScore (jointScore s K) measurable_snd.comap_le).toFun := by
  have ht := exists_observedScore (jointScore s K) measurable_snd
  rw [← Measure.snd, Measure.snd_compProd] at ht
  exact ht

def kernelScore (s : Score μ p) (K : Kernel X Y) [IsMarkovKernel K] :
    Score (K ∘ₘ μ) p := (exists_kernelScore s K).choose

theorem kernelScore_stronglyMeasurable (s : Score μ p) (K : Kernel X Y)
    [IsMarkovKernel K] : StronglyMeasurable (kernelScore s K).toFun :=
  (exists_kernelScore s K).choose_spec.1

/-- The kernel output score pulled back to the joint space is its conditional expectation. -/
theorem kernelScore_comp_snd (s : Score μ p) (K : Kernel X Y) [IsMarkovKernel K] :
    (kernelScore s K).toFun ∘ Prod.snd =
      (conditionalScore (jointScore s K) measurable_snd.comap_le).toFun :=
  (exists_kernelScore s K).choose_spec.2

theorem kernelScore_fisher_quadratic (s : Score μ p) (K : Kernel X Y)
    [IsMarkovKernel K] (h : E p) :
    ⟪h, fisherInformation (kernelScore s K) h⟫ =
      ⟪h, fisherInformation
        (conditionalScore (jointScore s K) measurable_snd.comap_le) h⟫ := by
  rw [fisherInformation_quadratic, fisherInformation_quadratic]
  have hi := integral_map (μ := μ ⊗ₘ K) measurable_snd.aemeasurable
    (by rw [← Measure.snd, Measure.snd_compProd]; exact
      ((kernelScore s K).memLp.inner_const h).integrable_sq.aestronglyMeasurable)
  rw [← Measure.snd, Measure.snd_compProd] at hi
  rw [hi]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x =>
    congrArg (fun v : E p => ⟪v, h⟫ ^ 2) (congrFun (kernelScore_comp_snd s K) x)

/-- General Markov randomization cannot increase fixed-distribution Fisher information. -/
theorem kernelScore_fisher_le (s : Score μ p) (K : Kernel X Y) [IsMarkovKernel K] :
    LoewnerLE (fisherInformation (kernelScore s K)) (fisherInformation s) := by
  refine ⟨?_, fun h => ?_⟩
  · simp [fisherInformation_selfAdjoint]
  · change 0 ≤ ⟪h, fisherInformation s h - fisherInformation (kernelScore s K) h⟫
    rw [inner_sub_right, sub_nonneg, kernelScore_fisher_quadratic,
      ← jointScore_fisher_quadratic s K h]
    exact conditionalScore_fisher_quadratic_le (jointScore s K) measurable_snd.comap_le h

/-- Different strongly measurable conditional-score versions agree under the output law. -/
theorem kernelScore_unique (s : Score μ p) (K : Kernel X Y) [IsMarkovKernel K]
    (t : Score (K ∘ₘ μ) p) (ht : StronglyMeasurable t.toFun)
    (heq : t.toFun ∘ Prod.snd =ᵐ[μ ⊗ₘ K]
      (conditionalScore (jointScore s K) measurable_snd.comap_le).toFun) :
    t.toFun =ᵐ[K ∘ₘ μ] (kernelScore s K).toFun := by
  have hout : (μ ⊗ₘ K).map Prod.snd = K ∘ₘ μ := Measure.snd_compProd μ K
  have ha : t.toFun =ᵐ[(μ ⊗ₘ K).map Prod.snd] (kernelScore s K).toFun := by
    apply (ae_map_iff measurable_snd.aemeasurable
      (measurableSet_eq_fun ht.measurable (kernelScore_stronglyMeasurable s K).measurable)).mpr
    filter_upwards [heq] with x hx
    exact hx.trans (congrFun (kernelScore_comp_snd s K) x).symm
  simpa only [hout] using ha

end FormalDP
end

end

section

/-! Fixed-distribution sum-score and Fisher scaling in `lem:markov-dqm`.
The DQM product rule is a separate model-level obligation. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
namespace FormalDP
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} [IsProbabilityMeasure μ] {p : ℕ}

/-- The centered L² sum of the individual scores, including an empty sample. -/
def iidScore (s : Score μ p) (n : ℕ) : Score (iidLaw μ n) p where
  toFun := fun S => ∑ i, s.toFun (S i)
  memLp := memLp_finsetSum _ fun i _ =>
    s.memLp.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => μ) i)
  centered := by
    have hint (i : Fin n) : Integrable (fun S : Dataset X n => s.toFun (S i)) (iidLaw μ n) :=
      (s.memLp.comp_measurePreserving
        (measurePreserving_eval (fun _ : Fin n => μ) i)).integrable (by norm_num)
    rw [integral_finsetSum _ (fun i _ => hint i)]
    have hi (i : Fin n) : (∫ S, s.toFun (S i) ∂iidLaw μ n) = 0 := by
      have hmap := integral_map (μ := iidLaw μ n) (measurable_pi_apply i).aemeasurable
        (by rw [iidLaw_coordinate]; exact s.memLp.aestronglyMeasurable)
      rw [iidLaw_coordinate] at hmap
      exact hmap.symm.trans s.centered
    simp_rw [hi, Finset.sum_const_zero]

theorem iidScore_inner (s : Score μ p) (n : ℕ) (h : E p) (S : Dataset X n) :
    ⟪(iidScore s n).toFun S, h⟫ = ∑ i, ⟪s.toFun (S i), h⟫ := by
  simp [iidScore, sum_inner]

/-- Independence gives exact sample-size scaling, without positive-definiteness assumptions. -/
theorem iidScore_fisher_quadratic (s : Score μ p) (n : ℕ) (h : E p) :
    ⟪h, fisherInformation (iidScore s n) h⟫ =
      (n : ℝ) * ⟪h, fisherInformation s h⟫ := by
  have hv := variance_sum_pi (μ := fun _ : Fin n => μ)
    (X := fun _ x => ⟪s.toFun x, h⟫) (fun _ => s.memLp.inner_const h)
  have heq : (∑ i : Fin n, fun S : Dataset X n => ⟪s.toFun (S i), h⟫) =
      (fun S => ⟪(iidScore s n).toFun S, h⟫) := by
    funext S
    simp only [Finset.sum_apply, iidScore_inner]
  rw [heq] at hv
  change Var[(fun S => ⟪(iidScore s n).toFun S, h⟫); iidLaw μ n] = _ at hv
  rw [variance_of_integral_eq_zero
    ((iidScore s n).memLp.inner_const h).aestronglyMeasurable.aemeasurable
    (score_mean_inner (iidScore s n) h)] at hv
  simp_rw [variance_of_integral_eq_zero (s.memLp.inner_const h).aestronglyMeasurable.aemeasurable
    (score_mean_inner s h)] at hv
  rw [fisherInformation_quadratic, fisherInformation_quadratic]
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hv

/-- The complete Fisher operator scales by the sample size. -/
theorem iidScore_fisher (s : Score μ p) (n : ℕ) :
    fisherInformation (iidScore s n) = (n : ℝ) • fisherInformation s := by
  apply selfAdjoint_eq_of_quadratic_eq (fisherInformation_selfAdjoint _)
    (by simp [fisherInformation_selfAdjoint])
  intro h
  simpa only [smul_apply, inner_smul_right] using
    iidScore_fisher_quadratic s n h

theorem iidScore_zero (s : Score μ p) : (iidScore s 0).toFun = 0 := by
  funext S
  simp [iidScore]

/-- The sum-score conditional representation for an arbitrary randomized sample release. -/
theorem iidKernelScore_comp_snd (s : Score μ p) (n : ℕ)
    (K : Kernel (Dataset X n) Y) [IsMarkovKernel K] :
    (kernelScore (iidScore s n) K).toFun ∘ Prod.snd =
      (iidLaw μ n ⊗ₘ K)[(fun z => ∑ i, s.toFun (z.1 i)) |
        (inferInstance : MeasurableSpace Y).comap Prod.snd] :=
  kernelScore_comp_snd (iidScore s n) K

/-- Every randomized sample release has Fisher bounded by n times input Fisher. -/
theorem iidKernelScore_fisher_le (s : Score μ p) (n : ℕ)
    (K : Kernel (Dataset X n) Y) [IsMarkovKernel K] :
    LoewnerLE (fisherInformation (kernelScore (iidScore s n) K))
      ((n : ℝ) • fisherInformation s) := by
  rw [← iidScore_fisher]
  exact kernelScore_fisher_le (iidScore s n) K

end FormalDP
end

end

open MeasureTheory
open scoped RealInnerProductSpace
namespace FormalDP
variable {X : Type*} {m : MeasurableSpace X} [mX : MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P] {p d : ℕ}
theorem scoreOperator_condExp (s : Score P p) (hm : m ≤ mX)
    (hs : AEStronglyMeasurable[m] s.toFun P) {f : X → E d} (hf : MemLp f 2 P) :
    scoreOperator s (P[f | m]) (hf.condExp (by norm_num)) = scoreOperator s f hf := by
  ext1 h
  simp only [scoreOperator_apply]
  have hpull := condExp_smul_of_aestronglyMeasurable_left (hs.inner_const)
    (score_integrand_integrable s hf h) (hf.integrable (by norm_num))
  calc
    _ = ∫ x, P[(fun x => ⟪s.toFun x, h⟫ • f x) | m] x ∂P := integral_congr_ae hpull.symm
    _ = _ := integral_condExp hm
end FormalDP
