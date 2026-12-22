import FormalDP.Privacy.RecordContraction
import FormalDP.Privacy.Composition
import FormalDP.Probability.TotalVariation
import FormalDP.Statistics.DensityModels.MixedKernelTV
import Mathlib.Probability.Distributions.Bernoulli

/-!
# PrivateStatistics / ApproximateDPTV

This file connects the event-wise approximate-DP interface to the
event-defined probability total variation distance.  The proof is purely
measure-theoretic and therefore does not assume that either output law is
absolutely continuous with respect to the other.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace FormalDP

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z] {n : ℕ}

/-- Adjacent output laws of an `(ε, δ)`-DP mechanism have a direct event-TV
bound.  The finite bound is written in real coordinates only at the final
step; the event hypotheses remain native `ENNReal` inequalities. -/
theorem IsApproxDP.probabilityTV_le_of_adjacent
    (M : Mechanism X Z n) {ε δ : ℝ} (hM : IsApproxDP M ε δ)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) {S T : Dataset X n}
    (hST : Adjacent S T) :
    probabilityTV (M.kernel S) (M.kernel T) ≤
      ENNReal.ofReal (Real.exp ε - 1 + δ) := by
  have hc : 1 ≤ approxDPFactor ε := approxDPFactor_ge_one hε
  have hc_top : approxDPFactor ε ≠ ∞ := by
    simp [approxDPFactor]
  have hd_top : approxDPDefect δ ≠ ∞ := by
    simp [approxDPDefect]
  have htv := probabilityTV_le_of_event_affine
    (M.kernel S) (M.kernel T) (approxDPFactor ε) (approxDPDefect δ) hc hc_top hd_top
    (fun A hA => hM S T hST A hA)
    (fun A hA => hM T S hST.symm A hA)
  simpa [approxDPFactor, approxDPDefect,
    ENNReal.toReal_ofReal (Real.exp_pos ε).le,
    ENNReal.toReal_ofReal hδ] using htv

/-- The same finite event-TV bound covers the reflexive branch of
`AtMostOneChange`; this is the form convenient for pointwise mixture
arguments, where a selected pair of datasets may coincide. -/
theorem IsApproxDP.probabilityTV_le_of_atMostOneChange
    (M : Mechanism X Z n) {ε δ : ℝ} (hM : IsApproxDP M ε δ)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) {S T : Dataset X n}
    (hST : AtMostOneChange S T) :
    probabilityTV (M.kernel S) (M.kernel T) ≤
      ENNReal.ofReal (Real.exp ε - 1 + δ) := by
  rcases (atMostOneChange_iff S T).mp hST with rfl | hAdj
  · rw [probabilityTV_self]
    exact bot_le
  · exact hM.probabilityTV_le_of_adjacent M hε hδ hAdj

/-- A finite record-replacement chain gives the corresponding event-TV bound.
The chain factor and defect are kept in their exact finite form, so this
interface also covers zero privacy budgets and zero changed records. -/
theorem IsApproxDP.probabilityTV_le_of_changeCount
    (M : Mechanism X Z n) {ε δ : ℝ} (hM : IsApproxDP M ε δ)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (S T : Dataset X n) :
    probabilityTV (M.kernel S) (M.kernel T) ≤
      ENNReal.ofReal
        ((recordContractionFactor ε 1 ^ datasetChangeCount S T).toReal - 1 +
          (recordContractionDefect ε δ 1 (datasetChangeCount S T)).toReal) := by
  let r := datasetChangeCount S T
  let c := recordContractionFactor ε 1 ^ r
  let d := recordContractionDefect ε δ 1 r
  have hfactor : 1 ≤ recordContractionFactor ε 1 :=
    recordContractionFactor_ge_one hε zero_le_one
  have hc : 1 ≤ c := by
    exact one_le_pow₀ hfactor
  have hc_top : c ≠ ∞ := by
    dsimp [c]
    apply ENNReal.pow_ne_top
    simp [recordContractionFactor]
  have hd_top : d ≠ ∞ := by
    dsimp [d]
    rw [recordContractionDefect_eq_ofReal r hε hδ zero_le_one]
    exact ENNReal.ofReal_ne_top
  have hPQ : ∀ A : Set Z, MeasurableSet A → M.kernel S A ≤ c * M.kernel T A + d := by
    intro A hA
    dsimp [c, d, r]
    exact hM.changeCount_bound M hε hδ S T A hA
  have hQP : ∀ A : Set Z, MeasurableSet A → M.kernel T A ≤ c * M.kernel S A + d := by
    intro A hA
    have h := hM.changeCount_bound M hε hδ T S A hA
    simpa only [datasetChangeCount_symm T S] using h
  have htv := probabilityTV_le_of_event_affine
    (M.kernel S) (M.kernel T) c d hc hc_top hd_top hPQ hQP
  simpa only [c, d, r] using htv

/-- Mixing two measurable dataset selections through one approximate-DP
mechanism costs the total variation of the mixing laws plus a uniform bound
on the pointwise record-change TV error.  The input laws may be arbitrary;
finite-support mixtures are a direct special case. -/
theorem probabilityTV_bind_comap_le_add_of_changeCount
    {I : Type*} [MeasurableSpace I] (P Q : Measure I) (M : Mechanism X Z n)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (f g : I → Dataset X n) (hf : Measurable f) (hg : Measurable g)
    {ε δ : ℝ} (hM : IsApproxDP M ε δ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (d : ℝ≥0∞) (hd : d ≠ ∞)
    (hchange : ∀ i, ENNReal.ofReal
      ((recordContractionFactor ε 1 ^ datasetChangeCount (f i) (g i)).toReal - 1 +
        (recordContractionDefect ε δ 1 (datasetChangeCount (f i) (g i))).toReal) ≤ d) :
    probabilityTV (P.bind (M.kernel.comap f hf)) (Q.bind (M.kernel.comap g hg)) ≤
      probabilityTV P Q + d := by
  apply probabilityTV_bind_le_add_of_kernel_probabilityTV_le
    P Q (M.kernel.comap f hf) (M.kernel.comap g hg) d hd
  intro i
  change probabilityTV (M.kernel (f i)) (M.kernel (g i)) ≤ d
  exact (hM.probabilityTV_le_of_changeCount M hε hδ (f i) (g i)).trans (hchange i)

/-- The one-record specialization of the measurable mixture bridge.  It is
useful when each paired input is either identical or adjacent, so the error
term is the single-record DP modulus. -/
theorem probabilityTV_bind_comap_le_add_of_atMostOneChange
    {I : Type*} [MeasurableSpace I] (P Q : Measure I) (M : Mechanism X Z n)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (f g : I → Dataset X n) (hf : Measurable f) (hg : Measurable g)
    {ε δ : ℝ} (hM : IsApproxDP M ε δ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hchange : ∀ i, AtMostOneChange (f i) (g i)) :
    probabilityTV (P.bind (M.kernel.comap f hf)) (Q.bind (M.kernel.comap g hg)) ≤
      probabilityTV P Q + ENNReal.ofReal (Real.exp ε - 1 + δ) := by
  apply probabilityTV_bind_le_add_of_kernel_probabilityTV_le
    P Q (M.kernel.comap f hf) (M.kernel.comap g hg)
    (ENNReal.ofReal (Real.exp ε - 1 + δ)) ENNReal.ofReal_ne_top
  intro i
  change probabilityTV (M.kernel (f i)) (M.kernel (g i)) ≤
    ENNReal.ofReal (Real.exp ε - 1 + δ)
  exact hM.probabilityTV_le_of_atMostOneChange M hε hδ (hchange i)

/-! The next lemma is the finite one-coordinate averaging step from the DP
product-contraction proof.  It is stated at the level of the conditional
output probability `x ↦ K (F x) A`; the input laws remain arbitrary
probability measures, and their TV distance is kept explicit. -/

/-- A DP mechanism averaged over a measurable one-record family has the
finite oscillation bound used in the record-contraction argument.

The proof takes the infimum of the conditional event probabilities to obtain
the exact interval width `exp ε - 1 + δ`.  Thus the pointwise DP comparison is
used only to control the oscillation of the conditional test; it is not
mistaken for a comparison of the input laws. -/
theorem IsApproxDP.integral_kernel_event_le_of_atMostOneChange
    (M : Mechanism X Z n) {ε δ : ℝ} (hM : IsApproxDP M ε δ)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (F : X → Dataset X n) (hF : Measurable F)
    (A : Set Z) (hA : MeasurableSet A)
    (hchange : ∀ x y, AtMostOneChange (F x) (F y)) :
    ∫ x, (M.kernel (F x) A).toReal ∂P ≤
      ∫ x, (M.kernel (F x) A).toReal ∂Q +
        (Real.exp ε - 1 + δ) * (probabilityTV P Q).toReal := by
  let g : X → ℝ := fun x => (M.kernel (F x) A).toReal
  have hg : Measurable g :=
    ((M.kernel.measurable_coe hA).comp hF).ennreal_toReal
  have hg0 : ∀ x, 0 ≤ g x := fun x => ENNReal.toReal_nonneg
  have hg1 : ∀ x, g x ≤ 1 := by
    intro x
    exact ENNReal.toReal_mono ENNReal.one_ne_top
      (prob_le_one : M.kernel (F x) A ≤ 1)
  have hpair : ∀ x y, g x ≤ g y + (Real.exp ε - 1 + δ) := by
    intro x y
    have hxy : M.kernel (F x) A ≤
        approxDPFactor ε * M.kernel (F y) A + approxDPDefect δ :=
      (isApproxDP_iff_atMostOneChange M hε hδ).mp hM (F x) (F y)
        (hchange x y) A hA
    have hc_top : approxDPFactor ε ≠ ∞ := by simp [approxDPFactor]
    have hd_top : approxDPDefect δ ≠ ∞ := by simp [approxDPDefect]
    have hsum_top : approxDPFactor ε * M.kernel (F y) A +
        approxDPDefect δ ≠ ∞ :=
      ENNReal.add_ne_top.mpr
        ⟨ENNReal.mul_ne_top hc_top (measure_ne_top _ _), hd_top⟩
    have hreal := ENNReal.toReal_mono hsum_top hxy
    rw [ENNReal.toReal_add
          (ENNReal.mul_ne_top hc_top (measure_ne_top _ _)) hd_top,
      ENNReal.toReal_mul] at hreal
    simp only [approxDPFactor, approxDPDefect,
      ENNReal.toReal_ofReal (Real.exp_pos ε).le,
      ENNReal.toReal_ofReal hδ] at hreal
    have hreal' : g x ≤ Real.exp ε * g y + δ := by
      simpa [g] using hreal
    have hmul : (Real.exp ε - 1) * g y ≤ Real.exp ε - 1 := by
      simpa using (mul_le_mul_of_nonneg_left (hg1 y)
        (sub_nonneg.mpr (Real.one_le_exp hε)))
    linarith
  let s : Set ℝ := Set.range g
  letI : Nonempty X := nonempty_of_isProbabilityMeasure P
  have hne : s.Nonempty := Set.range_nonempty g
  have hbdd : BddBelow s := by
    refine ⟨0, ?_⟩
    intro z hz
    rcases hz with ⟨x, rfl⟩
    exact hg0 x
  let m : ℝ := sInf s
  have hm (x : X) : m ≤ g x := by
    exact csInf_le hbdd ⟨x, rfl⟩
  have hupper (x : X) : g x ≤ m + (Real.exp ε - 1 + δ) := by
    have hh : g x - (Real.exp ε - 1 + δ) ≤ m := by
      apply le_csInf hne
      intro z hz
      rcases hz with ⟨y, rfl⟩
      linarith [hpair x y]
    linarith
  have hbound := integral_sub_le_probabilityTV_of_bounds P Q g hg m
    (m + (Real.exp ε - 1 + δ)) hm hupper
  have hwidth : 0 ≤ Real.exp ε - 1 + δ := by
    linarith [Real.one_le_exp hε]
  dsimp [g] at hbound ⊢
  linarith

/-- The one-sided refinement of the DP oscillation bound.  Writing
`t = probabilityTV P Q`, the averaged event probability obeys
`E_P g ≤ (1 + (exp ε - 1)t) E_Q g + δ t`.  The lower envelope of the
conditional event probabilities is retained in the proof, which is what
produces the multiplicative factor rather than the coarser additive TV bound. -/
theorem IsApproxDP.integral_kernel_event_affine_le_of_atMostOneChange
    (M : Mechanism X Z n) {ε δ : ℝ} (hM : IsApproxDP M ε δ)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (F : X → Dataset X n) (hF : Measurable F)
    (A : Set Z) (hA : MeasurableSet A)
    (hchange : ∀ x y, AtMostOneChange (F x) (F y)) :
    ∫ x, (M.kernel (F x) A).toReal ∂P ≤
      (1 + (Real.exp ε - 1) * (probabilityTV P Q).toReal) *
        ∫ x, (M.kernel (F x) A).toReal ∂Q +
      δ * (probabilityTV P Q).toReal := by
  let g : X → ℝ := fun x => (M.kernel (F x) A).toReal
  have hg : Measurable g :=
    ((M.kernel.measurable_coe hA).comp hF).ennreal_toReal
  have hg0 : ∀ x, 0 ≤ g x := fun x => ENNReal.toReal_nonneg
  have hg1 : ∀ x, g x ≤ 1 := by
    intro x
    exact ENNReal.toReal_mono ENNReal.one_ne_top
      (prob_le_one : M.kernel (F x) A ≤ 1)
  have hg_int (R : Measure X) [IsProbabilityMeasure R] : Integrable g R :=
    Integrable.of_bound hg.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hg0 x)]
        exact hg1 x)
  have hpair : ∀ x y, g x ≤ Real.exp ε * g y + δ := by
    intro x y
    have hxy : M.kernel (F x) A ≤
        approxDPFactor ε * M.kernel (F y) A + approxDPDefect δ :=
      (isApproxDP_iff_atMostOneChange M hε hδ).mp hM (F x) (F y)
        (hchange x y) A hA
    have hc_top : approxDPFactor ε ≠ ∞ := by simp [approxDPFactor]
    have hd_top : approxDPDefect δ ≠ ∞ := by simp [approxDPDefect]
    have hsum_top : approxDPFactor ε * M.kernel (F y) A +
        approxDPDefect δ ≠ ∞ :=
      ENNReal.add_ne_top.mpr
        ⟨ENNReal.mul_ne_top hc_top (measure_ne_top _ _), hd_top⟩
    have hreal := ENNReal.toReal_mono hsum_top hxy
    rw [ENNReal.toReal_add
          (ENNReal.mul_ne_top hc_top (measure_ne_top _ _)) hd_top,
      ENNReal.toReal_mul] at hreal
    simp only [approxDPFactor, approxDPDefect,
      ENNReal.toReal_ofReal (Real.exp_pos ε).le,
      ENNReal.toReal_ofReal hδ] at hreal
    simpa [g] using hreal
  let s : Set ℝ := Set.range g
  letI : Nonempty X := nonempty_of_isProbabilityMeasure P
  have hne : s.Nonempty := Set.range_nonempty g
  have hbdd : BddBelow s := by
    refine ⟨0, ?_⟩
    intro z hz
    rcases hz with ⟨x, rfl⟩
    exact hg0 x
  let m : ℝ := sInf s
  have hm (x : X) : m ≤ g x := csInf_le hbdd ⟨x, rfl⟩
  have hupper (x : X) : g x ≤ Real.exp ε * m + δ := by
    by_contra hnot
    have hcpos : 0 < Real.exp ε := Real.exp_pos ε
    have hlt : Real.exp ε * m < g x - δ := by linarith
    let η : ℝ := (g x - δ - Real.exp ε * m) / Real.exp ε
    have hη : 0 < η := by
      dsimp [η]
      exact div_pos (by linarith) hcpos
    obtain ⟨z, hz, hzlt⟩ := Real.lt_sInf_add_pos (s := s) hne hη
    rcases hz with ⟨y, rfl⟩
    change g y < m + η at hzlt
    have hmul := mul_lt_mul_of_pos_left hzlt hcpos
    have hmul' : Real.exp ε * g y <
        Real.exp ε * m + (g x - δ - Real.exp ε * m) := by
      calc
        Real.exp ε * g y < Real.exp ε * (m + η) := hmul
        _ = Real.exp ε * m + (g x - δ - Real.exp ε * m) := by
          dsimp [η]
          field_simp
    linarith [hpair x y, hmul']
  have hbound := integral_sub_le_probabilityTV_of_bounds P Q g hg m
    (Real.exp ε * m + δ) hm hupper
  have hmQ : m ≤ ∫ x, g x ∂Q := by
    have h := integral_mono (integrable_const m) (hg_int Q) hm
    simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul, mul_one] using h
  have ht : 0 ≤ (probabilityTV P Q).toReal := ENNReal.toReal_nonneg
  have ha : 0 ≤ Real.exp ε - 1 := sub_nonneg.mpr (Real.one_le_exp hε)
  have hwidth : Real.exp ε * m + δ - m ≤
      (Real.exp ε - 1) * (∫ x, g x ∂Q) + δ := by
    have hm_mul : (Real.exp ε - 1) * m ≤
        (Real.exp ε - 1) * (∫ x, g x ∂Q) :=
      mul_le_mul_of_nonneg_left hmQ ha
    linarith
  have hscaled := mul_le_mul_of_nonneg_right hwidth ht
  dsimp [g] at hbound ⊢
  linarith

/-- Event probabilities of a measurable kernel pullback can be written as the
`ofReal` of the integral of its pointwise event probabilities. -/
theorem bind_comap_event_eq_ofReal_integral_toReal
    (P : Measure X) [IsProbabilityMeasure P] (M : Mechanism X Z n)
    (F : X → Dataset X n) (hF : Measurable F)
    (A : Set Z) (hA : MeasurableSet A) :
    (P.bind (M.kernel.comap F hF)) A =
      ENNReal.ofReal (∫ x, (M.kernel (F x) A).toReal ∂P) := by
  let g : X → ℝ := fun x => (M.kernel (F x) A).toReal
  have hg : Measurable g :=
    ((M.kernel.measurable_coe hA).comp hF).ennreal_toReal
  have hg0 : ∀ x, 0 ≤ g x := fun x => ENNReal.toReal_nonneg
  have hg1 : ∀ x, g x ≤ 1 := by
    intro x
    exact ENNReal.toReal_mono ENNReal.one_ne_top
      (prob_le_one : M.kernel (F x) A ≤ 1)
  have hg_int : Integrable g P :=
    Integrable.of_bound hg.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hg0 x)]
        exact hg1 x)
  rw [Measure.bind_apply hA (M.kernel.comap F hF).aemeasurable]
  have he : (fun x => (M.kernel.comap F hF x) A) =ᵐ[P]
      (fun x => ENNReal.ofReal (g x)) := by
    filter_upwards [] with x
    simp [g, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  calc
    (∫⁻ x, (M.kernel.comap F hF x) A ∂P) =
        ∫⁻ x, ENNReal.ofReal (g x) ∂P := lintegral_congr_ae he
    _ = ENNReal.ofReal (∫ x, g x ∂P) :=
      (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hg_int
        (Filter.Eventually.of_forall hg0)).symm

/-- A one-sided event-affine bound after averaging a jointly measurable DP
kernel over a record law.  It is the measure-level form used in finite mixed
product recursions. -/
theorem probabilityTV_bind_averagedKernel_event_affine_le_of_atMostOneChange
    {C : Type*} [MeasurableSpace C]
    (P Q : Measure X) (R : Measure C) (M : Mechanism X Z n)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    (F : C × X → Dataset X n) (hF : Measurable F)
    {ε δ : ℝ} (hM : IsApproxDP M ε δ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hchange : ∀ c x y, AtMostOneChange (F (c, x)) (F (c, y)))
    (A : Set Z) (hA : MeasurableSet A) :
    (R.bind (averagedKernel (M.kernel.comap F hF) P)) A ≤
      recordContractionFactor ε (probabilityTV P Q).toReal *
        (R.bind (averagedKernel (M.kernel.comap F hF) Q)) A +
      ENNReal.ofReal (δ * (probabilityTV P Q).toReal) := by
  let K : Kernel (C × X) Z := M.kernel.comap F hF
  let KP : Kernel C Z := averagedKernel K P
  let KQ : Kernel C Z := averagedKernel K Q
  let t : ℝ := (probabilityTV P Q).toReal
  let c : ℝ := 1 + (Real.exp ε - 1) * t
  let d : ℝ := δ * t
  have ht : 0 ≤ t := ENNReal.toReal_nonneg
  have hγ : 0 ≤ Real.exp ε - 1 := sub_nonneg.mpr (Real.one_le_exp hε)
  have hc : 0 ≤ c := by dsimp [c]; linarith [mul_nonneg hγ ht]
  have hd : 0 ≤ d := mul_nonneg hδ ht
  have hpoint : ∀ c₀, ∀ B : Set Z, MeasurableSet B →
      KP c₀ B ≤ ENNReal.ofReal c * KQ c₀ B + ENNReal.ofReal d := by
    intro c₀ B hB
    let Fc : X → Dataset X n := fun x => F (c₀, x)
    have hFc : Measurable Fc := hF.comp (measurable_const.prodMk measurable_id)
    have hchg := hchange c₀
    have hi := IsApproxDP.integral_kernel_event_affine_le_of_atMostOneChange
      M hM hε hδ P Q Fc hFc B hB hchg
    have hKP : KP c₀ = K.comap (fun x => (c₀, x)) (by fun_prop) ∘ₘ P := by
      dsimp [KP]
      exact averagedKernel_apply K P c₀
    have hKQ : KQ c₀ = K.comap (fun x => (c₀, x)) (by fun_prop) ∘ₘ Q := by
      dsimp [KQ]
      exact averagedKernel_apply K Q c₀
    have heq : K.comap (fun x => (c₀, x)) (by fun_prop) =
        M.kernel.comap Fc hFc := by
      apply Kernel.ext
      intro x
      rw [Kernel.comap_apply, Kernel.comap_apply]
      rfl
    have hPc : KP c₀ B = ENNReal.ofReal
        (∫ x, (M.kernel (Fc x) B).toReal ∂P) := by
      rw [hKP, heq]
      exact bind_comap_event_eq_ofReal_integral_toReal P M Fc hFc B hB
    have hQc : KQ c₀ B = ENNReal.ofReal
        (∫ x, (M.kernel (Fc x) B).toReal ∂Q) := by
      rw [hKQ, heq]
      exact bind_comap_event_eq_ofReal_integral_toReal Q M Fc hFc B hB
    rw [hPc, hQc]
    have hi' : ∫ x, (M.kernel (Fc x) B).toReal ∂P ≤
        c * (∫ x, (M.kernel (Fc x) B).toReal ∂Q) + d := by
      simpa [c, d, t] using hi
    rw [← ENNReal.ofReal_mul hc]
    rw [← ENNReal.ofReal_add (mul_nonneg hc
      (integral_nonneg (fun x => ENNReal.toReal_nonneg))) hd]
    exact ENNReal.ofReal_le_ofReal hi'
  have hmix := probabilityTV_bind_event_le_of_kernel_event_le
    R R KP KQ (recordContractionFactor ε (probabilityTV P Q).toReal)
    (ENNReal.ofReal d) (by intro c₀ B hB; exact hpoint c₀ B hB) A hA
  simpa [KP, KQ, t, d, probabilityTV_self, recordContractionFactor, c] using hmix

/-- A measurable one-record family has an output-law TV modulus equal to the
DP event oscillation times the TV of its input law.  The family `F` is shared
by the two input laws, so this theorem is a genuine finite mixture bound and
does not compare an input probability measure with a dataset pointwise. -/
theorem probabilityTV_bind_comap_le_mul_of_atMostOneChange
    (P Q : Measure X) (M : Mechanism X Z n)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (F : X → Dataset X n) (hF : Measurable F)
    {ε δ : ℝ} (hM : IsApproxDP M ε δ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hchange : ∀ x y, AtMostOneChange (F x) (F y)) :
    probabilityTV (P.bind (M.kernel.comap F hF))
      (Q.bind (M.kernel.comap F hF)) ≤
      ENNReal.ofReal (Real.exp ε - 1 + δ) * probabilityTV P Q := by
  have htv_top : probabilityTV P Q ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (probabilityTV_le_one P Q)
  have hgamma : 0 ≤ Real.exp ε - 1 + δ := by
    linarith [Real.one_le_exp hε]
  apply iSup_le
  intro A
  apply iSup_le
  intro hA
  let g : X → ℝ := fun x => (M.kernel (F x) A).toReal
  have hg : Measurable g :=
    ((M.kernel.measurable_coe hA).comp hF).ennreal_toReal
  have hg0 : ∀ x, 0 ≤ g x := fun x => ENNReal.toReal_nonneg
  have hg1 : ∀ x, g x ≤ 1 := by
    intro x
    exact ENNReal.toReal_mono ENNReal.one_ne_top
      (prob_le_one : M.kernel (F x) A ≤ 1)
  have hg_int (R : Measure X) [IsProbabilityMeasure R] : Integrable g R :=
    Integrable.of_bound hg.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hg0 x)]
        exact hg1 x)
  let K := M.kernel.comap F hF
  have hbind (R : Measure X) [IsProbabilityMeasure R] :
      (R.bind K) A = ENNReal.ofReal (∫ x, g x ∂R) := by
    rw [Measure.bind_apply hA K.aemeasurable]
    have he : (fun x => K x A) =ᵐ[R] (fun x => ENNReal.ofReal (g x)) := by
      filter_upwards [] with x
      simp [K, g, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    calc
      (∫⁻ x, (K x) A ∂R) = ∫⁻ x, ENNReal.ofReal (g x) ∂R :=
        lintegral_congr_ae he
      _ = ENNReal.ofReal (∫ x, g x ∂R) :=
        (MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hg_int R)
          (Filter.Eventually.of_forall hg0)).symm
  have hPQ := IsApproxDP.integral_kernel_event_le_of_atMostOneChange M hM hε hδ
    P Q F hF A hA hchange
  have hQP := IsApproxDP.integral_kernel_event_le_of_atMostOneChange M hM hε hδ
    Q P F hF A hA hchange
  have hP := hbind P
  have hQ := hbind Q
  have hPQ' : ((P.bind K) A).toReal ≤ ((Q.bind K) A).toReal +
      (Real.exp ε - 1 + δ) * (probabilityTV P Q).toReal := by
    rw [hP, hQ]
    rw [ENNReal.toReal_ofReal (integral_nonneg (fun x => hg0 x)),
      ENNReal.toReal_ofReal (integral_nonneg (fun x => hg0 x))]
    exact hPQ
  have hQP' : ((Q.bind K) A).toReal ≤ ((P.bind K) A).toReal +
      (Real.exp ε - 1 + δ) * (probabilityTV P Q).toReal := by
    rw [hP, hQ]
    rw [ENNReal.toReal_ofReal (integral_nonneg (fun x => hg0 x)),
      ENNReal.toReal_ofReal (integral_nonneg (fun x => hg0 x))]
    simpa only [probabilityTV_symm] using hQP
  have hreal : |((P.bind K) A).toReal - ((Q.bind K) A).toReal| ≤
      (Real.exp ε - 1 + δ) * (probabilityTV P Q).toReal := by
    rw [abs_le]
    constructor <;> linarith
  have hleft : ENNReal.ofReal
      |((P.bind K) A).toReal - ((Q.bind K) A).toReal| ≤
      ENNReal.ofReal (Real.exp ε - 1 + δ) * probabilityTV P Q := by
    calc
      _ ≤ ENNReal.ofReal
          ((Real.exp ε - 1 + δ) * (probabilityTV P Q).toReal) :=
        ENNReal.ofReal_le_ofReal hreal
      _ = ENNReal.ofReal (Real.exp ε - 1 + δ) * probabilityTV P Q := by
        rw [ENNReal.ofReal_mul hgamma, ENNReal.ofReal_toReal htv_top]
  simpa [K, Measure.real_def] using hleft

/-- The common-context form of the one-coordinate product step.  The context
law is averaged through a Markov kernel after the record law is mixed, so the
pointwise DP modulus is multiplied by `probabilityTV P Q` before the common
context is integrated out. -/
theorem probabilityTV_bind_averagedKernel_le_mul_of_atMostOneChange
    {C : Type*} [MeasurableSpace C]
    (P Q : Measure X) (R : Measure C) (M : Mechanism X Z n)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    (F : C × X → Dataset X n) (hF : Measurable F)
    {ε δ : ℝ} (hM : IsApproxDP M ε δ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hchange : ∀ c x y, AtMostOneChange (F (c, x)) (F (c, y))) :
    probabilityTV
        (R.bind (averagedKernel (M.kernel.comap F hF) P))
        (R.bind (averagedKernel (M.kernel.comap F hF) Q)) ≤
      ENNReal.ofReal (Real.exp ε - 1 + δ) * probabilityTV P Q := by
  let K : Kernel (C × X) Z := M.kernel.comap F hF
  let KP : Kernel C Z := averagedKernel K P
  let KQ : Kernel C Z := averagedKernel K Q
  have htv_top : probabilityTV P Q ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (probabilityTV_le_one P Q)
  have hgamma : 0 ≤ Real.exp ε - 1 + δ := by
    linarith [Real.one_le_exp hε]
  have hd : ENNReal.ofReal (Real.exp ε - 1 + δ) * probabilityTV P Q ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top htv_top
  have hpoint : ∀ c, probabilityTV (KP c) (KQ c) ≤
      ENNReal.ofReal (Real.exp ε - 1 + δ) * probabilityTV P Q := by
    intro c
    have hKP : KP c = K.comap (fun x => (c, x)) (by fun_prop) ∘ₘ P := by
      dsimp [KP]
      exact averagedKernel_apply K P c
    have hKQ : KQ c = K.comap (fun x => (c, x)) (by fun_prop) ∘ₘ Q := by
      dsimp [KQ]
      exact averagedKernel_apply K Q c
    let Fc : X → Dataset X n := fun x => F (c, x)
    have hFc : Measurable Fc := hF.comp (measurable_const.prodMk measurable_id)
    have hc := probabilityTV_bind_comap_le_mul_of_atMostOneChange
      P Q M Fc hFc hM hε hδ (hchange c)
    have heq : K.comap (fun x => (c, x)) (by fun_prop) =
        M.kernel.comap Fc hFc := by
      apply Kernel.ext
      intro x
      rw [Kernel.comap_apply, Kernel.comap_apply]
      rfl
    simpa only [hKP, hKQ, heq] using hc
  have h := probabilityTV_bind_le_add_of_kernel_probabilityTV_le
    R R KP KQ (ENNReal.ofReal (Real.exp ε - 1 + δ) * probabilityTV P Q) hd hpoint
  simpa [KP, KQ, probabilityTV_self] using h

/-! The finite mixed-product interface below records the exact law identities
needed to specialize the common-context step to an iid prefix. This
argument uses a coordinatewise TV comparison to obtain a bound
that is additive in the number of coordinates. -/

/-- Replacing the next coordinate in a finite mixed iid law costs at most the
single-record DP TV modulus times the TV of the two record laws. -/
theorem probabilityTV_mixedIID_step_le
    (P Q : Measure X) (M : Mechanism X Z n)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ε δ : ℝ} (hM : IsApproxDP M ε δ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    {k : ℕ} (hk : k < n) :
    probabilityTV
      (M.kernel ∘ₘ mixedIIDLaw P Q (k + 1) n)
      (M.kernel ∘ₘ mixedIIDLaw P Q k n) ≤
      ENNReal.ofReal (Real.exp ε - 1 + δ) * probabilityTV P Q := by
  let i : Fin n := ⟨k, hk⟩
  let F : Dataset X n × X → Dataset X n := fun z => Function.update z.1 i z.2
  have hF : Measurable F := by
    apply measurable_pi_lambda
    intro j
    by_cases hj : j = i
    · subst j
      simpa [F] using (measurable_snd : Measurable (Prod.snd : Dataset X n × X → X))
    · simp only [F, Function.update_of_ne hj]
      exact (measurable_pi_apply j).comp measurable_fst
  have hchange : ∀ c x y, AtMostOneChange (F (c, x)) (F (c, y)) := by
    intro c x y
    classical
    by_cases hxy : x = y
    · subst y
      exact (atMostOneChange_iff _ _).mpr (Or.inl rfl)
    · apply (atMostOneChange_iff _ _).mpr
      right
      apply (adjacent_iff_update _ _).mpr
      refine ⟨i, y, ?_, ?_⟩
      · simpa [F] using (fun h : y = x => hxy h.symm)
      · funext j
        by_cases hj : j = i
        · subst j
          simp [F]
        · simp [F, Function.update_of_ne hj]
  let R := mixedIIDLaw P Q k n
  let K : Kernel (Dataset X n × X) Z := M.kernel.comap F hF
  let KP : Kernel (Dataset X n) Z := averagedKernel K P
  let KQ : Kernel (Dataset X n) Z := averagedKernel K Q
  have hav := probabilityTV_bind_averagedKernel_le_mul_of_atMostOneChange
    (P := P) (Q := Q) (R := R) M F hF hM hε hδ hchange
  have hKP : R.bind KP = K ∘ₘ (R.prod P) := by
    dsimp [KP]
    exact averagedKernel_measure_comp K P R
  have hKQ : R.bind KQ = K ∘ₘ (R.prod Q) := by
    dsimp [KQ]
    exact averagedKernel_measure_comp K Q R
  have hleft : M.kernel ∘ₘ mixedIIDLaw P Q (k + 1) n = R.bind KP := by
    rw [hKP]
    ext A hA
    rw [Measure.bind_apply hA K.aemeasurable,
      Measure.bind_apply hA M.kernel.aemeasurable]
    rw [← mixedIIDLaw_update (P := P) (Q := Q) hk]
    rw [lintegral_map (M.kernel.measurable_coe hA) hF]
    rfl
  have hrefresh : (R.prod Q).map F = R := by
    let ν : Fin n → Measure X := fun j => if j.val < k then P else Q
    have hbase : R = Measure.pi ν := rfl
    have hreplace := pi_update_replace ν Q i
    have hν : Function.update ν i Q = ν := by
      funext j
      by_cases hji : j = i
      · subst j
        simp [ν, i]
      · simp only [Function.update_of_ne hji]
    simpa [hbase, F, i, ν, hν] using hreplace
  have hright : M.kernel ∘ₘ mixedIIDLaw P Q k n = R.bind KQ := by
    rw [hKQ]
    ext A hA
    rw [Measure.bind_apply hA K.aemeasurable,
      Measure.bind_apply hA M.kernel.aemeasurable]
    change (∫⁻ a, (M.kernel a) A ∂R) =
      ∫⁻ z, (K z) A ∂(R.prod Q)
    calc
      (∫⁻ a, (M.kernel a) A ∂R) =
          ∫⁻ a, (M.kernel a) A ∂((R.prod Q).map F) := by rw [hrefresh]
      _ = ∫⁻ z, (M.kernel (F z)) A ∂(R.prod Q) := by
        rw [lintegral_map (M.kernel.measurable_coe hA) hF]
      _ = ∫⁻ z, (K z) A ∂(R.prod Q) := by rfl
  have hav' : probabilityTV (R.bind KP) (R.bind KQ) ≤
      ENNReal.ofReal (Real.exp ε - 1 + δ) * probabilityTV P Q := by
    exact hav
  have htv_eq : probabilityTV
      (M.kernel ∘ₘ mixedIIDLaw P Q (k + 1) n)
      (M.kernel ∘ₘ mixedIIDLaw P Q k n) =
      probabilityTV (R.bind KP) (R.bind KQ) := by
    simp only [hleft, hright]
  rw [htv_eq]
  exact hav'

/-! The coordinate step can be telescoped over a finite mixed iid path.  This
bound is additive in the number of coordinates. It follows directly
from the DP-to-TV comparison without assuming an affine
record-contraction recursion. -/

/-- Finite mixed iid output TV bound obtained by summing the coordinatewise
DP steps.  The two endpoint laws are the all-`P` and all-`Q` product laws. -/
theorem probabilityTV_mixedIID_telescope_le
    (P Q : Measure X) (M : Mechanism X Z n)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ε δ : ℝ} (hM : IsApproxDP M ε δ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    probabilityTV
      (M.kernel ∘ₘ mixedIIDLaw P Q n n)
      (M.kernel ∘ₘ mixedIIDLaw P Q 0 n) ≤
      (n : ℝ≥0∞) * ENNReal.ofReal (Real.exp ε - 1 + δ) * probabilityTV P Q := by
  let b : ℝ≥0∞ := ENNReal.ofReal (Real.exp ε - 1 + δ) * probabilityTV P Q
  let U : ℕ → Measure Z := fun r => M.kernel ∘ₘ mixedIIDLaw P Q r n
  have hbound : ∀ r ≤ n, probabilityTV (U r) (U 0) ≤ (r : ℝ≥0∞) * b := by
    intro r hr
    induction r with
    | zero => simp [U, probabilityTV_self]
    | succ r ihr =>
        have hstep := probabilityTV_mixedIID_step_le
          (P := P) (Q := Q) (M := M) hM hε hδ
          (k := r) (Nat.lt_of_succ_le hr)
        have htri := probabilityTV_triangle (U (r + 1)) (U r) (U 0)
        calc
          probabilityTV (U (r + 1)) (U 0) ≤
              probabilityTV (U (r + 1)) (U r) + probabilityTV (U r) (U 0) := htri
          _ ≤ b + (r : ℝ≥0∞) * b :=
            add_le_add hstep (ihr (Nat.le_of_succ_le hr))
          _ = ((r + 1 : ℕ) : ℝ≥0∞) * b := by
            push_cast
            ring
  have h := hbound n (le_refl n)
  simpa [U, b, mul_assoc] using h

/-- The finite iid transport bound with the coarse adjacent TV coefficient. -/
theorem probabilityTV_iidLaw_bind_approxDP_le
    (P Q : Measure X) (M : Mechanism X Z n)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ε δ : ℝ} (hM : IsApproxDP M ε δ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    probabilityTV ((iidLaw P n).bind M.kernel) ((iidLaw Q n).bind M.kernel) ≤
      (n : ℝ≥0∞) * ENNReal.ofReal (Real.exp ε - 1 + δ) * probabilityTV P Q := by
  simpa [mixedIIDLaw, iidLaw] using probabilityTV_mixedIID_telescope_le P Q M hM hε hδ

/-- The one-sided event inequality for one coordinate of the mixed iid path.
This is the affine counterpart of `probabilityTV_mixedIID_step_le`. -/
theorem probabilityTV_mixedIID_event_step_le
    (P Q : Measure X) (M : Mechanism X Z n)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ε δ : ℝ} (hM : IsApproxDP M ε δ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    {k : ℕ} (hk : k < n) (A : Set Z) (hA : MeasurableSet A) :
    (M.kernel ∘ₘ mixedIIDLaw P Q (k + 1) n) A ≤
      recordContractionFactor ε (probabilityTV P Q).toReal *
        (M.kernel ∘ₘ mixedIIDLaw P Q k n) A +
      ENNReal.ofReal (δ * (probabilityTV P Q).toReal) := by
  let i : Fin n := ⟨k, hk⟩
  let F : Dataset X n × X → Dataset X n := fun z => Function.update z.1 i z.2
  have hF : Measurable F := by
    apply measurable_pi_lambda
    intro j
    by_cases hj : j = i
    · subst j
      simpa [F] using (measurable_snd : Measurable (Prod.snd : Dataset X n × X → X))
    · simp only [F, Function.update_of_ne hj]
      exact (measurable_pi_apply j).comp measurable_fst
  have hchange : ∀ c x y, AtMostOneChange (F (c, x)) (F (c, y)) := by
    intro c x y
    classical
    by_cases hxy : x = y
    · subst y
      exact (atMostOneChange_iff _ _).mpr (Or.inl rfl)
    · apply (atMostOneChange_iff _ _).mpr
      right
      apply (adjacent_iff_update _ _).mpr
      refine ⟨i, y, ?_, ?_⟩
      · simpa [F] using (fun h : y = x => hxy h.symm)
      · funext j
        by_cases hj : j = i
        · subst j
          simp [F]
        · simp [F, Function.update_of_ne hj]
  let R := mixedIIDLaw P Q k n
  let K : Kernel (Dataset X n × X) Z := M.kernel.comap F hF
  let KP : Kernel (Dataset X n) Z := averagedKernel K P
  let KQ : Kernel (Dataset X n) Z := averagedKernel K Q
  have hav := probabilityTV_bind_averagedKernel_event_affine_le_of_atMostOneChange
    (P := P) (Q := Q) (R := R) M F hF hM hε hδ hchange A hA
  have hKP : R.bind KP = K ∘ₘ (R.prod P) := by
    dsimp [KP]
    exact averagedKernel_measure_comp K P R
  have hKQ : R.bind KQ = K ∘ₘ (R.prod Q) := by
    dsimp [KQ]
    exact averagedKernel_measure_comp K Q R
  have hleft : M.kernel ∘ₘ mixedIIDLaw P Q (k + 1) n = R.bind KP := by
    rw [hKP]
    ext B hB
    rw [Measure.bind_apply hB K.aemeasurable,
      Measure.bind_apply hB M.kernel.aemeasurable]
    rw [← mixedIIDLaw_update (P := P) (Q := Q) hk]
    rw [lintegral_map (M.kernel.measurable_coe hB) hF]
    rfl
  have hrefresh : (R.prod Q).map F = R := by
    let ν : Fin n → Measure X := fun j => if j.val < k then P else Q
    have hbase : R = Measure.pi ν := rfl
    have hreplace := pi_update_replace ν Q i
    have hν : Function.update ν i Q = ν := by
      funext j
      by_cases hji : j = i
      · subst j
        simp [ν, i]
      · simp only [Function.update_of_ne hji]
    simpa [hbase, F, i, ν, hν] using hreplace
  have hright : M.kernel ∘ₘ mixedIIDLaw P Q k n = R.bind KQ := by
    rw [hKQ]
    ext B hB
    rw [Measure.bind_apply hB K.aemeasurable,
      Measure.bind_apply hB M.kernel.aemeasurable]
    change (∫⁻ a, (M.kernel a) B ∂R) =
      ∫⁻ z, (K z) B ∂(R.prod Q)
    calc
      (∫⁻ a, (M.kernel a) B ∂R) =
          ∫⁻ a, (M.kernel a) B ∂((R.prod Q).map F) := by rw [hrefresh]
      _ = ∫⁻ z, (M.kernel (F z)) B ∂(R.prod Q) := by
        rw [lintegral_map (M.kernel.measurable_coe hB) hF]
      _ = ∫⁻ z, (K z) B ∂(R.prod Q) := by rfl
  have hav' : (R.bind KP) A ≤
      recordContractionFactor ε (probabilityTV P Q).toReal *
        (R.bind KQ) A + ENNReal.ofReal (δ * (probabilityTV P Q).toReal) := by
    exact hav
  simpa only [hleft, hright] using hav'

/-- Exact finite record-level TV contraction for a DP mechanism.  The proof
uses the one-sided mixed-product recurrence in both directions and keeps the
division-free finite geometric defect, including zero privacy budgets and
zero input TV. -/
theorem probabilityTV_mixedIID_record_contraction
    (P Q : Measure X) (M : Mechanism X Z n)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ε δ : ℝ} (hM : IsApproxDP M ε δ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    probabilityTV
      (M.kernel ∘ₘ mixedIIDLaw P Q n n)
      (M.kernel ∘ₘ mixedIIDLaw P Q 0 n) ≤
      ENNReal.ofReal
        ((recordContractionFactor ε (probabilityTV P Q).toReal ^ n).toReal - 1 +
          (recordContractionDefect ε δ (probabilityTV P Q).toReal n).toReal) := by
  let c : ℝ≥0∞ := recordContractionFactor ε (probabilityTV P Q).toReal
  let d : ℝ≥0∞ := ENNReal.ofReal (δ * (probabilityTV P Q).toReal)
  let U : ℕ → Measure Z := fun r => M.kernel ∘ₘ mixedIIDLaw P Q r n
  have ht : 0 ≤ (probabilityTV P Q).toReal := ENNReal.toReal_nonneg
  have hc : 1 ≤ c := by
    dsimp [c]
    exact recordContractionFactor_ge_one hε ht
  have hc_top : c ≠ ∞ := by
    simp [c, recordContractionFactor]
  have hd : d ≠ ∞ := by simp [d]
  have hsum_top : (∑ i ∈ Finset.range n, c ^ i) ≠ ∞ := by
    rw [ENNReal.sum_ne_top]
    intro i hi
    exact ENNReal.pow_ne_top hc_top
  have hD_top : d * (∑ i ∈ Finset.range n, c ^ i) ≠ ∞ :=
    ENNReal.mul_ne_top hd hsum_top
  have hforward : ∀ A : Set Z, MeasurableSet A →
      U n A ≤ c ^ n * U 0 A + d * (∑ i ∈ Finset.range n, c ^ i) := by
    intro A hA
    have h := affine_iteration_bound
      (fun r => U r A) c d n (by
        intro i hi
        have hs := probabilityTV_mixedIID_event_step_le
          (P := P) (Q := Q) (M := M) hM hε hδ
          (k := i) hi A hA
        simpa [U, c, d] using hs)
    exact h
  have hbackward : ∀ A : Set Z, MeasurableSet A →
      U 0 A ≤ c ^ n * U n A + d * (∑ i ∈ Finset.range n, c ^ i) := by
    intro A hA
    have h := affine_iteration_bound
      (fun r => (M.kernel ∘ₘ mixedIIDLaw Q P r n) A) c d n (by
        intro i hi
        have hs := probabilityTV_mixedIID_event_step_le
          (P := Q) (Q := P) (M := M) hM hε hδ
          (k := i) hi A hA
        simpa [c, d, probabilityTV_symm] using hs)
    simpa [U, mixedIIDLaw] using h
  have htv := probabilityTV_le_of_event_affine
    (U n) (U 0) (c ^ n) (d * (∑ i ∈ Finset.range n, c ^ i))
    (one_le_pow₀ hc) (ENNReal.pow_ne_top hc_top) hD_top hforward hbackward
  simpa [U, c, d, recordContractionDefect] using htv

/-! The one-sided event form of the same finite record recursion is exported
separately for weak-limit arguments, where a TV bound alone is insufficient. -/

theorem mixedIID_record_event_le
    (P Q : Measure X) (M : Mechanism X Z n)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ε δ : ℝ} (hM : IsApproxDP M ε δ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (A : Set Z) (hA : MeasurableSet A) :
    (M.kernel ∘ₘ mixedIIDLaw P Q n n) A ≤
      recordContractionFactor ε (probabilityTV P Q).toReal ^ n *
        (M.kernel ∘ₘ mixedIIDLaw P Q 0 n) A +
      recordContractionDefect ε δ (probabilityTV P Q).toReal n := by
  let c : ℝ≥0∞ := recordContractionFactor ε (probabilityTV P Q).toReal
  let d : ℝ≥0∞ := ENNReal.ofReal (δ * (probabilityTV P Q).toReal)
  let U : ℕ → Measure Z := fun r => M.kernel ∘ₘ mixedIIDLaw P Q r n
  have ht : 0 ≤ (probabilityTV P Q).toReal := ENNReal.toReal_nonneg
  have hc : 1 ≤ c := by
    dsimp [c]
    exact recordContractionFactor_ge_one hε ht
  have h := affine_iteration_bound (fun r => U r A) c d n (by
    intro i hi
    have hs := probabilityTV_mixedIID_event_step_le
      (P := P) (Q := Q) (M := M) hM hε hδ
      (k := i) hi A hA
    simpa [U, c, d] using hs)
  simpa [U, c, d, recordContractionDefect] using h

/-! Sharp adjacent TV and product transport. -/

/-- The sharp uniform TV bound between adjacent output laws of an
`(ε, δ)`-DP mechanism. -/
def approxDPAdjacentTVBound (ε δ : ℝ) : ℝ :=
  (Real.exp ε - 1 + 2 * δ) / (Real.exp ε + 1)

private theorem approxDPAdjacentTVBound_nonneg {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    0 ≤ approxDPAdjacentTVBound ε δ := by
  unfold approxDPAdjacentTVBound
  exact div_nonneg (by linarith [Real.one_le_exp hε]) (by positivity)

private theorem approxDP_event_iff_real (P Q : Measure Z)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {ε δ : ℝ}
    (hδ : 0 ≤ δ) (A : Set Z) :
    P A ≤ approxDPFactor ε * Q A + approxDPDefect δ ↔
      P.real A ≤ Real.exp ε * Q.real A + δ := by
  rw [← ofReal_measureReal (μ := P), ← ofReal_measureReal (μ := Q), approxDPFactor,
    approxDPDefect, ← ENNReal.ofReal_mul (Real.exp_pos ε).le,
    ← ENNReal.ofReal_add (mul_nonneg (Real.exp_pos ε).le measureReal_nonneg) hδ]
  exact ENNReal.ofReal_le_ofReal_iff (add_nonneg
    (mul_nonneg (Real.exp_pos ε).le measureReal_nonneg) hδ)

/-- Using privacy in opposite directions on an event and on its complement
gives the sharp adjacent TV bound for any symmetric input relation. -/
theorem IsApproxDPKernel.probabilityTV_le_of_symmetric
    {D : Type*} [MeasurableSpace D] (K : Kernel D Z) [IsMarkovKernel K]
    {R : D → D → Prop} {ε δ : ℝ} (hK : IsApproxDPKernel K R ε δ)
    (hR : ∀ ⦃x y⦄, R x y → R y x) (hδ : 0 ≤ δ) {x y : D} (hxy : R x y) :
    probabilityTV (K x) (K y) ≤ ENNReal.ofReal (approxDPAdjacentTVBound ε δ) := by
  have hdiff {u v : D} (huv : R u v) (A : Set Z) (hA : MeasurableSet A) :
      (K u).real A - (K v).real A ≤ approxDPAdjacentTVBound ε δ := by
    have hA' := (approxDP_event_iff_real (K u) (K v) hδ A).mp (hK u v huv A hA)
    have hAc := (approxDP_event_iff_real (K v) (K u) hδ Aᶜ).mp
      (hK v u (hR huv) Aᶜ hA.compl)
    rw [probReal_compl_eq_one_sub hA, probReal_compl_eq_one_sub hA] at hAc
    unfold approxDPAdjacentTVBound
    apply (le_div_iff₀ (by positivity : 0 < Real.exp ε + 1)).mpr
    linarith
  refine iSup_le fun A => iSup_le fun hA => ENNReal.ofReal_le_ofReal ?_
  rw [abs_le]
  exact ⟨by linarith [hdiff (hR hxy) A hA], hdiff hxy A hA⟩

/-- The sharp adjacent-law comparison in the dataset formulation. -/
theorem IsApproxDP.probabilityTV_le_adjacent_sharp
    (M : Mechanism X Z n) {ε δ : ℝ} (hM : IsApproxDP M ε δ) (hδ : 0 ≤ δ)
    {S T : Dataset X n} (hST : Adjacent S T) :
    probabilityTV (M.kernel S) (M.kernel T) ≤
      ENNReal.ofReal (approxDPAdjacentTVBound ε δ) :=
  IsApproxDPKernel.probabilityTV_le_of_symmetric M.kernel hM
    (by intro _ _ h; exact h.symm) hδ hST

/-- An oscillation bound on fiber event probabilities survives mixing, with
the TV between input laws as a factor. -/
private theorem probabilityTV_bind_le_of_event_oscillation
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (K : Kernel X Z) [IsMarkovKernel K] (b : ℝ) (hb : 0 ≤ b)
    (hK : ∀ x y (A : Set Z), MeasurableSet A → (K x).real A ≤ (K y).real A + b) :
    probabilityTV (P.bind K) (Q.bind K) ≤ ENNReal.ofReal b * probabilityTV P Q := by
  letI : Nonempty X := nonempty_of_isProbabilityMeasure P
  refine iSup_le fun A => iSup_le fun hA => ?_
  let g : X → ℝ := fun x => (K x).real A
  let m : ℝ := sInf (Set.range g)
  have hg : Measurable g := (K.measurable_coe hA).ennreal_toReal
  have hm (x : X) : m ≤ g x :=
    csInf_le ⟨0, fun _ ⟨y, hy⟩ => hy ▸ measureReal_nonneg⟩ ⟨x, rfl⟩
  have hupper (x : X) : g x ≤ m + b := by
    have h : g x - b ≤ m := le_csInf (Set.range_nonempty _) (by
      rintro _ ⟨y, rfl⟩
      exact sub_le_iff_le_add.mpr (hK x y A hA))
    linarith
  have hcompare (U V : Measure X) [IsProbabilityMeasure U] [IsProbabilityMeasure V] :
      (U.bind K).real A - (V.bind K).real A ≤ b * (probabilityTV U V).toReal := by
    have hbind (W : Measure X) [IsProbabilityMeasure W] :
        (W.bind K).real A = ∫ x, g x ∂W := by
      rw [Measure.real_def, Measure.bind_apply hA K.aemeasurable]
      exact (integral_toReal (K.measurable_coe hA).aemeasurable
        (Filter.Eventually.of_forall fun x => measure_lt_top (K x) A)).symm
    have h := integral_sub_le_probabilityTV_of_bounds U V g hg m (m + b) hm hupper
    rwa [← hbind U, ← hbind V, add_sub_cancel_left] at h
  have htop := ne_top_of_le_ne_top ENNReal.one_ne_top (probabilityTV_le_one P Q)
  rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_mul hb]
  apply ENNReal.ofReal_le_ofReal
  rw [abs_le]
  have hback := hcompare Q P
  rw [probabilityTV_symm Q P] at hback
  exact ⟨by linarith, hcompare P Q⟩

/-- Independent record laws may differ at every position. Replacing their
laws one coordinate at a time yields the sharp-coefficient TV comparison
with the trivial bound of one retained. -/
theorem probabilityTV_pi_bind_approxDP_le
    (P Q : Fin n → Measure X) [∀ i, IsProbabilityMeasure (P i)]
    [∀ i, IsProbabilityMeasure (Q i)]
    (M : Mechanism X Z n) {ε δ : ℝ} (hM : IsApproxDP M ε δ)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    probabilityTV ((Measure.pi P).bind M.kernel) ((Measure.pi Q).bind M.kernel) ≤
      min 1 (ENNReal.ofReal (approxDPAdjacentTVBound ε δ) *
        ∑ i, probabilityTV (P i) (Q i)) := by
  classical
  let b := approxDPAdjacentTVBound ε δ
  have hb : 0 ≤ b := approxDPAdjacentTVBound_nonneg hε hδ
  let mix (s : Finset (Fin n)) (i : Fin n) := if i ∈ s then P i else Q i
  letI (s : Finset (Fin n)) (i : Fin n) : IsProbabilityMeasure (mix s i) := by
    dsimp [mix]
    split <;> infer_instance
  let out (s : Finset (Fin n)) := (Measure.pi (mix s)).bind M.kernel
  letI (s : Finset (Fin n)) : IsProbabilityMeasure (out s) := by
    dsimp [out]
    infer_instance
  have hstep (s : Finset (Fin n)) (i : Fin n) (hi : i ∉ s) :
      probabilityTV (out (insert i s)) (out s) ≤
        ENNReal.ofReal b * probabilityTV (P i) (Q i) := by
    let R := Measure.pi (mix s)
    letI : IsProbabilityMeasure R := inferInstanceAs (IsProbabilityMeasure (Measure.pi (mix s)))
    let F : Dataset X n × X → Dataset X n := fun z => Function.update z.1 i z.2
    have hF : Measurable F := measurable_update'
    let K := M.kernel.comap F hF
    let L (V : Measure X) := averagedKernel K V
    letI (V : Measure X) [IsProbabilityMeasure V] : IsMarkovKernel (L V) := by
      dsimp [L, K]
      infer_instance
    have heq (V : Measure X) [IsProbabilityMeasure V] (s' : Finset (Fin n))
        (hs' : Function.update (mix s) i V = mix s') :
        out s' = R.bind (L V) := by
      have hmap : (R.prod V).map F = Measure.pi (mix s') := by
        simpa only [hs'] using pi_update_replace (mix s) V i
      change (Measure.pi (mix s')).bind M.kernel = R.bind (averagedKernel K V)
      rw [averagedKernel_measure_comp, ← hmap]
      ext A hA
      rw [Measure.bind_apply hA M.kernel.aemeasurable, Measure.bind_apply hA K.aemeasurable,
        lintegral_map (M.kernel.measurable_coe hA) hF]
      rfl
    have hleft : out (insert i s) = R.bind (L (P i)) := by
      apply heq
      funext j
      by_cases hj : j = i
      · subst j
        simp [mix]
      · simp [mix, hj]
    have hright : out s = R.bind (L (Q i)) :=
      heq (Q i) s (by rw [← show mix s i = Q i by simp [mix, hi], Function.update_eq_self])
    have hpoint (c : Dataset X n) :
        probabilityTV (L (P i) c) (L (Q i) c) ≤
          ENNReal.ofReal b * probabilityTV (P i) (Q i) := by
      have hc : Measurable (fun x : X => (c, x)) := measurable_const.prodMk measurable_id
      let Kc := K.comap (fun x => (c, x)) hc
      have hL (V : Measure X) [IsProbabilityMeasure V] : L V c = V.bind Kc :=
        averagedKernel_apply K V c
      have hosc (x y : X) (A : Set Z) (hA : MeasurableSet A) :
          (Kc x).real A ≤ (Kc y).real A + b := by
        by_cases hxy : x = y
        · subst y
          linarith
        have hadj : Adjacent (F (c, x)) (F (c, y)) := by
          refine ⟨i, ?_, fun j hj => ?_⟩
          · simpa [F] using hxy
          · simp [F, Function.update_of_ne hj]
        have htv := hM.probabilityTV_le_adjacent_sharp M hδ hadj
        have hA' := (probabilityTV_event_le (M.kernel (F (c, x)))
          (M.kernel (F (c, y))) A hA).trans htv
        have hdiff := (ENNReal.ofReal_le_ofReal_iff hb).mp hA'
        change (M.kernel (F (c, x))).real A ≤ (M.kernel (F (c, y))).real A + b
        linarith [le_abs_self ((M.kernel (F (c, x))).real A - (M.kernel (F (c, y))).real A)]
      simpa only [← hL (P i), ← hL (Q i)] using
        probabilityTV_bind_le_of_event_oscillation (P i) (Q i) Kc b hb hosc
    have hd : ENNReal.ofReal b * probabilityTV (P i) (Q i) ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ne_top_of_le_ne_top ENNReal.one_ne_top (probabilityTV_le_one (P i) (Q i)))
    simpa only [hleft, hright, probabilityTV_self, zero_add] using
      probabilityTV_bind_le_add_of_kernel_probabilityTV_le R R (L (P i)) (L (Q i))
        _ hd hpoint
  have htelescope (s : Finset (Fin n)) :
      probabilityTV (out s) (out ∅) ≤ ENNReal.ofReal b *
        ∑ i ∈ s, probabilityTV (P i) (Q i) := by
    induction s using Finset.induction_on with
    | empty => simp [probabilityTV_self]
    | @insert i s hi ih =>
        calc
          probabilityTV (out (insert i s)) (out ∅) ≤
              probabilityTV (out (insert i s)) (out s) + probabilityTV (out s) (out ∅) :=
            probabilityTV_triangle _ _ _
          _ ≤ ENNReal.ofReal b * probabilityTV (P i) (Q i) +
              ENNReal.ofReal b * ∑ j ∈ s, probabilityTV (P j) (Q j) :=
            add_le_add (hstep s i hi) ih
          _ = _ := by rw [Finset.sum_insert hi, mul_add]
  have hP : out Finset.univ = (Measure.pi P).bind M.kernel := by simp [out, mix]
  have hQ : out ∅ = (Measure.pi Q).bind M.kernel := by simp [out, mix]
  refine le_min (probabilityTV_le_one _ _) ?_
  simpa only [hP, hQ, b] using htelescope Finset.univ

/-- On a domain consisting of two neighboring databases, a one-bit release
attains the sharp adjacent-law TV bound. -/
theorem exists_sharp_approxDP_bit {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    ∃ (K : Kernel Bool Bool) (_ : IsMarkovKernel K),
      IsApproxDPKernel K (fun x y => x ≠ y) ε δ ∧
      probabilityTV (K true) (K false) = ENNReal.ofReal (approxDPAdjacentTVBound ε δ) := by
  classical
  let t := Real.exp ε
  let u := (1 - δ) / (t + 1)
  have ht : 1 ≤ t := Real.one_le_exp hε
  have hden : 0 < t + 1 := by linarith
  have hu : 0 ≤ u := div_nonneg (by linarith) hden.le
  have hhalf : u ≤ 1 / 2 := (div_le_iff₀ hden).mpr (by linarith)
  have hud : u * (t + 1) = 1 - δ := (div_mul_cancel₀ _ hden.ne')
  have hforward : 1 - u = t * u + δ := by nlinarith
  have hback : u ≤ t * (1 - u) + δ := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ 1 - u by linarith)]
  let p : Set.Icc (0 : ℝ) 1 := ⟨1 - u, by constructor <;> linarith⟩
  let q : Set.Icc (0 : ℝ) 1 := ⟨u, by constructor <;> linarith⟩
  let P := bernoulliMeasure true false p
  let Q := bernoulliMeasure true false q
  let K := Kernel.piecewise (measurableSet_singleton true)
    (Kernel.const Bool P) (Kernel.const Bool Q)
  have hKtrue : K true = P := by simp [K, Kernel.piecewise_apply]
  have hKfalse : K false = Q := by simp [K, Kernel.piecewise_apply]
  have hcompare (A : Set Bool) (hA : MeasurableSet A) :
      (P.real A ≤ t * Q.real A + δ) ∧ (Q.real A ≤ t * P.real A + δ) := by
    by_cases hT : true ∈ A
    · by_cases hF : false ∈ A
      · simp only [P, Q, bernoulliMeasure_real_apply _ hA, hT, hF, if_true, mul_one]
        exact ⟨by linarith, by linarith⟩
      · simp only [P, Q, bernoulliMeasure_real_apply _ hA, hT, hF, if_true, if_false,
          unitInterval.coe_toNNReal]
        exact ⟨hforward.le, hback⟩
    · by_cases hF : false ∈ A
      · simp only [P, Q, bernoulliMeasure_real_apply _ hA, hT, hF, if_true, if_false,
          unitInterval.coe_toNNReal]
        exact ⟨by simpa [p, q, unitInterval.symm] using hback,
          by simpa [p, q, unitInterval.symm] using hforward.le⟩
      · simp only [P, Q, bernoulliMeasure_real_apply _ hA, hT, hF, if_false, mul_zero,
          zero_add, hδ, and_self]
  have hDP : IsApproxDPKernel K (fun x y => x ≠ y) ε δ := by
    intro x y hxy A hA
    cases x <;> cases y <;> simp at hxy
    · rw [hKfalse, hKtrue]
      exact (approxDP_event_iff_real Q P hδ A).mpr (hcompare A hA).2
    · rw [hKtrue, hKfalse]
      exact (approxDP_event_iff_real P Q hδ A).mpr (hcompare A hA).1
  refine ⟨K, inferInstance, hDP, le_antisymm ?_ ?_⟩
  · exact IsApproxDPKernel.probabilityTV_le_of_symmetric K hDP
      (by intro _ _ h; exact Ne.symm h) hδ (by decide)
  · have hA : MeasurableSet ({true} : Set Bool) := measurableSet_singleton _
    have h := probabilityTV_event_le (K true) (K false) {true} hA
    have hformula : approxDPAdjacentTVBound ε δ = (1 - u) - u := by
      unfold approxDPAdjacentTVBound
      change (t - 1 + 2 * δ) / (t + 1) = (1 - u) - u
      apply (div_eq_iff hden.ne').mpr
      nlinarith
    simpa [hKtrue, hKfalse, P, Q, p, q, bernoulliMeasure_real_apply _ hA, hformula,
      abs_of_nonneg (show 0 ≤ (1 - u) - u by linarith)] using h

end FormalDP
end
