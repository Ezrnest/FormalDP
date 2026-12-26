import FormalDP.Probability.PublicTranscript
import FormalDP.Probability.ConditionalRoot
import FormalDP.Statistics.DensityModels.TotalVariation
import Mathlib.MeasureTheory.Function.ConditionalExpectation.RadonNikodym
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The product-midpoint Hellinger comparison for adaptive public transcripts. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal MeasureTheory

namespace FormalDP
namespace PublicTranscript

variable {Ω ι : Type*} [mΩ : MeasurableSpace Ω] [Fintype ι]
variable {μ : Measure Ω} [IsFiniteMeasure μ]

omit [Fintype ι] mΩ in
private theorem expand_finite_observation {A : Type*} [Fintype A] [DecidableEq A]
    (X : Ω → A) (f : A → ℝ) :
    (fun x => f (X x)) = ∑ a, f a • eventIndicator (X ⁻¹' {a}) := by
  ext x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (X x)]
  · simp [eventIndicator]
  · intro a _ ha
    have hne : X x ≠ a := Ne.symm ha
    simp [eventIndicator, hne]
  · simp

/-- Posterior factorization on rectangles gives the corresponding expectation
identity for products of real statistics of finite site observations. -/
theorem PosteriorFactors.condExp_prod_finite {F : MeasurableSpace Ω}
    {M : ι → MeasurableSpace Ω} (hM : ∀ i, M i ≤ mΩ)
    (h : PosteriorFactors (mΩ := mΩ) μ F M)
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)]
    [∀ i, MeasurableSingletonClass (A i)]
    (state : ∀ i, Ω → A i) (hstate : ∀ i, @Measurable Ω (A i) (M i) _ (state i))
    (f : ∀ i, A i → ℝ) :
    μ[(fun x => ∏ i, f i (state i x)) | F] =ᵐ[μ]
      fun x => ∏ i, μ[(fun y => f i (state i y)) | F] x := by
  classical
  let E (i : ι) (a : A i) : Set Ω := state i ⁻¹' {a}
  have hE (i : ι) (a : A i) : MeasurableSet[M i] (E i a) :=
    hstate i (measurableSet_singleton a)
  let D (a : ∀ i, A i) : Set Ω := ⋂ i, E i (a i)
  have hD (a : ∀ i, A i) : MeasurableSet[mΩ] (D a) :=
    MeasurableSet.iInter (fun i => hM i _ (hE i (a i)))
  have h_int (B : Set Ω) (hB : MeasurableSet[mΩ] B) : Integrable (eventIndicator B) μ := by
    exact (integrable_const (1 : ℝ)).indicator hB
  have hJoint (a : ∀ i, A i) : D a = (fun x i => state i x) ⁻¹' {a} := by
    ext x
    simp [D, E, funext_iff]
  have hjoint :
      (fun x => ∏ i, f i (state i x)) = ∑ a, (∏ i, f i (a i)) • eventIndicator (D a) := by
    simpa only [hJoint] using
      expand_finite_observation (fun x i => state i x) (fun (a : ∀ i, A i) => ∏ i, f i (a i))
  have hsum (a : ∀ i, A i) :
      μ[((∏ i, f i (a i)) • eventIndicator (D a)) | F] =ᵐ[μ]
        fun x => ∏ i, (f i (a i) * μ[eventIndicator (E i (a i)) | F] x) := by
    filter_upwards [condExp_smul (μ := μ) (∏ i, f i (a i)) (eventIndicator (D a)) F,
      h (fun i => E i (a i)) (fun i => hE i (a i))] with x hx hy
    change μ[eventIndicator (D a) | F] x = _ at hy
    simpa only [Pi.smul_apply, smul_eq_mul, hy, Finset.prod_mul_distrib] using hx
  have hsingle (i : ι) :
      μ[(fun y => f i (state i y)) | F] =ᵐ[μ]
        fun x => ∑ a, f i a * μ[eventIndicator (E i a) | F] x := by
    rw [expand_finite_observation (state i) (f i)]
    refine (condExp_finsetSum (fun a _ => (h_int _ (hM i _ (hE i a))).smul (f i a)) F).trans ?_
    have hterm := ae_all_iff.2 fun a => condExp_smul (μ := μ) (f i a) (eventIndicator (E i a)) F
    filter_upwards [hterm] with x hx
    simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl (fun a _ => hx a)
  rw [hjoint]
  refine (condExp_finsetSum
    (fun a _ => (h_int _ (hD a)).smul (∏ i, f i (a i))) F).trans ?_
  filter_upwards [ae_all_iff.2 hsum, ae_all_iff.2 hsingle] with x hx hy
  simp only [Finset.sum_apply]
  simp_rw [hy]
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl (fun a _ => hx a)

/-- The affinity computed with a common probability reference. -/
def transcriptAffinity {Y : Type*} [MeasurableSpace Y]
    (reference left right : Measure Y) : ℝ :=
  ∫ y, Real.sqrt ((left.rnDeriv reference y).toReal * (right.rnDeriv reference y).toReal) ∂reference

/-- A simple product inequality for the factors of a product-midpoint affinity. -/
private theorem one_sub_prod_le_sum {t : ι → ℝ}
    (h0 : ∀ i, 0 ≤ t i) (h1 : ∀ i, t i ≤ 1) :
    1 - ∏ i, t i ≤ ∑ i, (1 - t i) := by
  classical
  suffices ∀ s : Finset ι, 1 - ∏ i ∈ s, t i ≤ ∑ i ∈ s, (1 - t i) by
    exact this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    have hm := mul_nonneg (sub_nonneg.mpr (h1 i))
      (sub_nonneg.mpr (Finset.prod_le_one₀ (fun j _ => h0 j) (fun j _ => h1 j) : ∏ j ∈ s, t j ≤ 1))
    linarith

private theorem integral_deficit_prod_le [IsProbabilityMeasure μ] {t : ι → Ω → ℝ}
    (ht : ∀ i, Measurable[mΩ] (t i))
    (ht0 : ∀ᵐ x ∂μ, ∀ i, 0 ≤ t i x) (ht1 : ∀ᵐ x ∂μ, ∀ i, t i x ≤ 1) :
    1 - (∫ x, ∏ i, t i x ∂μ) ≤ ∑ i, (1 - ∫ x, t i x ∂μ) := by
  have hti (i : ι) : Integrable (t i) μ := by
    refine (integrable_const (1 : ℝ)).mono' (ht i).aestronglyMeasurable ?_
    filter_upwards [ht0, ht1] with x hx0 hx1
    exact (Real.norm_of_nonneg (hx0 i)).le.trans (hx1 i)
  have htp : Integrable (fun x => ∏ i, t i x) μ := by
    refine (integrable_const (1 : ℝ)).mono'
      (Finset.measurable_fun_prod _ (fun i _ => ht i)).aestronglyMeasurable ?_
    filter_upwards [ht0, ht1] with x hx0 hx1
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ =>
      (Real.norm_of_nonneg (hx0 i)).le.trans (hx1 i)
  calc
    1 - (∫ x, ∏ i, t i x ∂μ) = ∫ x, 1 - ∏ i, t i x ∂μ := by
      rw [integral_sub (integrable_const 1) htp]
      simp
    _ ≤ ∫ x, ∑ i, (1 - t i x) ∂μ := by
      refine integral_mono_ae ((integrable_const 1).sub htp)
        (integrable_finsetSum _ (fun i _ => (integrable_const 1).sub (hti i))) ?_
      filter_upwards [ht0, ht1] with x hx0 hx1
      exact one_sub_prod_le_sum hx0 hx1
    _ = ∑ i, (1 - ∫ x, t i x ∂μ) := by
      rw [integral_finsetSum (f := fun i x => 1 - t i x) _
        (fun i _ => (integrable_const 1).sub (hti i))]
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_sub (integrable_const 1) (hti i)]
      simp

omit [Fintype ι] in
private theorem affinity_map_eq {Y : Type*} [MeasurableSpace Y] {T : Ω → Y}
    (hT : Measurable T) {P Q : Measure Ω} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hP : P ≪ μ) (hQ : Q ≪ μ) {p q : Ω → ℝ}
    (hp : μ[(fun x => (P.rnDeriv μ x).toReal) | MeasurableSpace.comap T inferInstance] =ᵐ[μ] p)
    (hq : μ[(fun x => (Q.rnDeriv μ x).toReal) | MeasurableSpace.comap T inferInstance] =ᵐ[μ] q) :
    transcriptAffinity (μ.map T) (P.map T) (Q.map T) = ∫ x, Real.sqrt (p x * q x) ∂μ := by
  letI : IsFiniteMeasure (μ.map T) := Measure.isFiniteMeasure_map μ T
  unfold transcriptAffinity
  rw [integral_map hT.aemeasurable]
  · apply integral_congr_ae
    filter_upwards [(toReal_rnDeriv_map hP hT).trans hp, (toReal_rnDeriv_map hQ hT).trans hq]
      with x hx hy
    rw [hx, hy]
  · exact (Real.continuous_sqrt.measurable.comp
      (((Measure.measurable_rnDeriv _ _).ennreal_toReal).mul
        ((Measure.measurable_rnDeriv _ _).ennreal_toReal))).aestronglyMeasurable

omit [Fintype ι] in
private theorem affinity_map_tilt_eq {Y : Type*} [MeasurableSpace Y] {T : Ω → Y}
    (hT : Measurable T) {p q p' q' : Ω → ℝ} (hpm : Measurable[mΩ] p) (hqm : Measurable[mΩ] q)
    (hp0 : ∀ x, 0 ≤ p x) (hq0 : ∀ x, 0 ≤ q x) {B : ℝ}
    (hpB : ∀ x, p x ≤ B) (hqB : ∀ x, q x ≤ B)
    (hp : μ[p | MeasurableSpace.comap T inferInstance] =ᵐ[μ] p') (hq : μ[q | MeasurableSpace.comap T inferInstance] =ᵐ[μ] q') :
    transcriptAffinity (μ.map T)
      ((μ.withDensity (fun x => ENNReal.ofReal (p x))).map T)
      ((μ.withDensity (fun x => ENNReal.ofReal (q x))).map T) =
        ∫ x, Real.sqrt (p' x * q' x) ∂μ := by
  let P := μ.withDensity (fun x => ENNReal.ofReal (p x))
  let Q := μ.withDensity (fun x => ENNReal.ofReal (q x))
  have hpi : Integrable p μ := (integrable_const B).mono' hpm.aestronglyMeasurable
    (ae_of_all _ fun x => (Real.norm_of_nonneg (hp0 x)).le.trans (hpB x))
  have hqi : Integrable q μ := (integrable_const B).mono' hqm.aestronglyMeasurable
    (ae_of_all _ fun x => (Real.norm_of_nonneg (hq0 x)).le.trans (hqB x))
  letI : IsFiniteMeasure P := isFiniteMeasure_withDensity_ofReal hpi.2
  letI : IsFiniteMeasure Q := isFiniteMeasure_withDensity_ofReal hqi.2
  have hrp : (fun x => (P.rnDeriv μ x).toReal) =ᵐ[μ] p := by
    filter_upwards [Measure.rnDeriv_withDensity μ hpm.ennreal_ofReal] with x hx
    rw [hx, ENNReal.toReal_ofReal (hp0 x)]
  have hrq : (fun x => (Q.rnDeriv μ x).toReal) =ᵐ[μ] q := by
    filter_upwards [Measure.rnDeriv_withDensity μ hqm.ennreal_ofReal] with x hx
    rw [hx, ENNReal.toReal_ofReal (hq0 x)]
  exact affinity_map_eq (mΩ := mΩ) hT (withDensity_absolutelyContinuous μ _)
    (withDensity_absolutelyContinuous μ _) ((condExp_congr_ae hrp).trans hp)
    ((condExp_congr_ae hrq).trans hq)

/-- Data likelihoods given by products of site factors tilt the product-midpoint
reference. The affinity deficit of the actual transcript laws is bounded by the
sum of deficits for the one-site tilts. The site databases are finite and the
transcript may be countably infinite. -/
theorem transcriptAffinity_product_midpoint [IsProbabilityMeasure μ]
    {Y : Type*} [MeasurableSpace Y] {T : Ω → Y} (hT : Measurable T)
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)]
    [∀ i, MeasurableSingletonClass (A i)]
    {M : ι → MeasurableSpace Ω} (hM : ∀ i, M i ≤ mΩ)
    (h : PosteriorFactors (mΩ := mΩ) μ (MeasurableSpace.comap T inferInstance) M)
    (state : ∀ i, Ω → A i) (hstate : ∀ i, @Measurable Ω (A i) (M i) _ (state i))
    (f : ∀ i, A i → ℝ) (hf : ∀ i a, f i a ∈ Icc (-1 : ℝ) 1) :
    let P := μ.withDensity (fun x => ENNReal.ofReal (∏ i, (1 + f i (state i x))))
    let Q := μ.withDensity (fun x => ENNReal.ofReal (∏ i, (1 - f i (state i x))))
    let S (i : ι) := μ.withDensity (fun x => ENNReal.ofReal (1 + f i (state i x)))
    let U (i : ι) := μ.withDensity (fun x => ENNReal.ofReal (1 - f i (state i x)))
    1 - transcriptAffinity (μ.map T) (P.map T) (Q.map T) ≤
      ∑ i, (1 - transcriptAffinity (μ.map T) ((S i).map T) ((U i).map T)) := by
  dsimp only
  let F := MeasurableSpace.comap T inferInstance
  have hF : F ≤ mΩ := hT.comap_le
  let s (i : ι) (x : Ω) := f i (state i x)
  have hs (i : ι) : Measurable[mΩ] (s i) :=
    (measurable_of_finite (f i)).comp ((hstate i).mono (hM i) le_rfl)
  have hsInt (i : ι) : Integrable (s i) μ := by
    refine (integrable_const (1 : ℝ)).mono' (hs i).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_le]
    exact hf i (state i x)
  let z (i : ι) := μ[s i | F]
  have hz0 (i : ι) : ∀ᵐ x ∂μ, -1 ≤ z i x := by
    have hn := condExp_mono (m := F) (integrable_const (-1 : ℝ)) (hsInt i)
      (ae_of_all _ fun x => (hf i (state i x)).1)
    rw [condExp_const hF] at hn
    exact hn
  have hz1 (i : ι) : ∀ᵐ x ∂μ, z i x ≤ 1 := by
    have hn := condExp_mono (m := F) (hsInt i) (integrable_const (1 : ℝ))
      (ae_of_all _ fun x => (hf i (state i x)).2)
    rw [condExp_const hF] at hn
    exact hn
  have hplus (i : ι) :
      μ[(fun x => 1 + s i x) | F] =ᵐ[μ] fun x => 1 + z i x := by
    have hi := condExp_add (integrable_const (1 : ℝ)) (hsInt i) F
    rw [condExp_const hF] at hi
    exact hi
  have hminus (i : ι) :
      μ[(fun x => 1 - s i x) | F] =ᵐ[μ] fun x => 1 - z i x := by
    have hi := condExp_sub (integrable_const (1 : ℝ)) (hsInt i) F
    rw [condExp_const hF] at hi
    exact hi
  have hPcond :
      μ[(fun x => ∏ i, (1 + s i x)) | F] =ᵐ[μ] fun x => ∏ i, (1 + z i x) := by
    refine (PosteriorFactors.condExp_prod_finite (mΩ := mΩ) hM h state hstate
      (fun i a => 1 + f i a)).trans ?_
    filter_upwards [ae_all_iff.2 hplus] with x hx
    exact Finset.prod_congr rfl (fun i _ => hx i)
  have hQcond :
      μ[(fun x => ∏ i, (1 - s i x)) | F] =ᵐ[μ] fun x => ∏ i, (1 - z i x) := by
    refine (PosteriorFactors.condExp_prod_finite (mΩ := mΩ) hM h state hstate
      (fun i a => 1 - f i a)).trans ?_
    filter_upwards [ae_all_iff.2 hminus] with x hx
    exact Finset.prod_congr rfl (fun i _ => hx i)
  have hpos (i : ι) (x : Ω) : 0 ≤ 1 + s i x := by
    linarith [(hf i (state i x)).1]
  have hneg (i : ι) (x : Ω) : 0 ≤ 1 - s i x := by
    linarith [(hf i (state i x)).2]
  have hp2 (i : ι) (x : Ω) : 1 + s i x ≤ 2 := by
    linarith [(hf i (state i x)).2]
  have hq2 (i : ι) (x : Ω) : 1 - s i x ≤ 2 := by
    linarith [(hf i (state i x)).1]
  have hpm (i : ι) : Measurable[mΩ] (fun x => 1 + s i x) := measurable_const.add (hs i)
  have hqm (i : ι) : Measurable[mΩ] (fun x => 1 - s i x) := measurable_const.sub (hs i)
  rw [affinity_map_tilt_eq (mΩ := mΩ) hT (Finset.measurable_fun_prod _ (fun i _ => hpm i))
    (Finset.measurable_fun_prod _ (fun i _ => hqm i))
    (fun x => Finset.prod_nonneg fun i _ => hpos i x)
    (fun x => Finset.prod_nonneg fun i _ => hneg i x)
    (fun x => Finset.prod_le_prod₀ (fun i _ => hpos i x) (fun i _ => hp2 i x))
    (fun x => Finset.prod_le_prod₀ (fun i _ => hneg i x) (fun i _ => hq2 i x)) hPcond hQcond]
  have hsingle (i : ι) :
      transcriptAffinity (@Measure.map Ω Y mΩ _ T μ)
        (@Measure.map Ω Y mΩ _ T (μ.withDensity (fun x => ENNReal.ofReal (1 + f i (state i x)))))
        (@Measure.map Ω Y mΩ _ T (μ.withDensity (fun x => ENNReal.ofReal (1 - f i (state i x))))) =
          ∫ x, Real.sqrt ((1 + z i x) * (1 - z i x)) ∂μ :=
    affinity_map_tilt_eq (mΩ := mΩ) hT (hpm i) (hqm i) (hpos i) (hneg i)
      (hp2 i) (hq2 i) (hplus i) (hminus i)
  simp_rw [hsingle]
  let t (i : ι) (x : Ω) := Real.sqrt ((1 + z i x) * (1 - z i x))
  have ht (i : ι) : Measurable[mΩ] (t i) :=
    Real.continuous_sqrt.measurable.comp
      ((measurable_const.add (stronglyMeasurable_condExp.measurable.mono hF le_rfl)).mul
        (measurable_const.sub (stronglyMeasurable_condExp.measurable.mono hF le_rfl)))
  have heq : (fun x => Real.sqrt ((∏ i, (1 + z i x)) * ∏ i, (1 - z i x))) =ᵐ[μ]
      fun x => ∏ i, t i x := by
    filter_upwards [ae_all_iff.2 hz0, ae_all_iff.2 hz1] with x hx0 hx1
    rw [← Finset.prod_mul_distrib, Real.sqrt_prod _ (fun i _ =>
      mul_nonneg (by linarith [hx0 i]) (by linarith [hx1 i]))]
  rw [integral_congr_ae heq]
  apply integral_deficit_prod_le (mΩ := mΩ) ht (ae_of_all _ fun x i => Real.sqrt_nonneg _)
  apply ae_of_all
  intro x i
  apply Real.sqrt_le_one.mpr
  nlinarith [sq_nonneg (z i x)]

omit [Fintype ι] [IsFiniteMeasure μ] in
private theorem sqrt_rnDeriv_memLp {P : Measure Ω} [IsFiniteMeasure P] :
    MemLp (fun x => Real.sqrt (P.rnDeriv μ x).toReal) 2 μ := by
  refine (memLp_two_iff_integrable_sq
    (Real.continuous_sqrt.measurable.comp
      (Measure.measurable_rnDeriv P μ).ennreal_toReal).aestronglyMeasurable).mpr ?_
  exact Measure.integrable_toReal_rnDeriv.congr (ae_of_all _ fun x =>
    (Real.sq_sqrt ENNReal.toReal_nonneg).symm)

omit [Fintype ι] in
/-- A measurable readout can only increase the Hellinger affinity. -/
theorem transcriptAffinity_map_mono {Y : Type*} [MeasurableSpace Y] {T : Ω → Y}
    (hT : Measurable T) {P Q : Measure Ω} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hP : P ≪ μ) (hQ : Q ≪ μ) :
    transcriptAffinity μ P Q ≤ transcriptAffinity (μ.map T) (P.map T) (Q.map T) := by
  let F := MeasurableSpace.comap T inferInstance
  have hF : F ≤ mΩ := hT.comap_le
  let p (x : Ω) := (P.rnDeriv μ x).toReal
  let q (x : Ω) := (Q.rnDeriv μ x).toReal
  let f (x : Ω) := Real.sqrt (p x)
  let g (x : Ω) := Real.sqrt (q x)
  have hf : MemLp f 2 μ := sqrt_rnDeriv_memLp (mΩ := mΩ) (P := P)
  have hg : MemLp g 2 μ := sqrt_rnDeriv_memLp (mΩ := mΩ) (P := Q)
  have hp : (fun x => f x ^ 2) = p := by
    funext x
    exact Real.sq_sqrt ENNReal.toReal_nonneg
  have hq : (fun x => g x ^ 2) = q := by
    funext x
    exact Real.sq_sqrt ENNReal.toReal_nonneg
  rw [affinity_map_eq (mΩ := mΩ) hT hP hQ (EventuallyEq.rfl) (EventuallyEq.rfl)]
  have hLp {r : Ω → ℝ} (hn : ∀ x, 0 ≤ r x) :
      MemLp (fun x => Real.sqrt (μ[r | F] x)) 2 μ := by
    refine (memLp_two_iff_integrable_sq
      (Real.continuous_sqrt.comp_stronglyMeasurable
        (stronglyMeasurable_condExp.mono hF)).aestronglyMeasurable).mpr ?_
    refine (integrable_condExp (m := F) (f := r)).congr ?_
    filter_upwards [condExp_nonneg (m := F) (μ := μ) (ae_of_all _ hn)] with x hx
    exact (Real.sq_sqrt hx).symm
  have hce := conditional_cauchySchwarz_sq (m := F) hf hg
  rw [hp, hq] at hce
  have hright : Integrable (fun x => Real.sqrt (μ[p | F] x * μ[q | F] x)) μ := by
    refine (integrable_product_of_memLp_two
      (hLp (r := p) (fun _ => ENNReal.toReal_nonneg))
      (hLp (r := q) (fun _ => ENNReal.toReal_nonneg))).congr ?_
    filter_upwards [condExp_nonneg (m := F) (μ := μ)
      (ae_of_all _ fun x => (ENNReal.toReal_nonneg : 0 ≤ p x))] with x hx
    exact (Real.sqrt_mul hx _).symm
  calc
    @transcriptAffinity Ω mΩ μ P Q = ∫ x, f x * g x ∂μ := by
      unfold transcriptAffinity
      congr 1
      funext x
      exact Real.sqrt_mul ENNReal.toReal_nonneg _
    _ = ∫ x, μ[(fun y => f y * g y) | F] x ∂μ := (integral_condExp hF).symm
    _ ≤ ∫ x, Real.sqrt (μ[p | F] x * μ[q | F] x) ∂μ := by
      apply integral_mono_ae integrable_condExp hright
      filter_upwards [hce] with x hx
      exact Real.le_sqrt_of_sq_le hx

/-- The product-midpoint comparison for the full protocol transcript,
including the sender identity at each round. A site state may additionally
contain an arbitrary private seed. -/
theorem Protocol.affinity_product_midpoint [IsProbabilityMeasure μ]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {Seed Message : Type*} {S : ι → Type*}
    [MeasurableSpace Seed] [MeasurableSpace Message] [∀ i, MeasurableSpace (S i)]
    (P : Protocol Seed S Message) (seed : Ω → Seed) (state : ∀ i, Ω → S i)
    (hseed : Measurable seed) (hstate : ∀ i, Measurable (state i))
    (hind : iIndep (fun i => MeasurableSpace.comap (state i) inferInstance) μ)
    (hpublic : Indep (⨆ i, MeasurableSpace.comap (state i) inferInstance)
      (MeasurableSpace.comap seed inferInstance) μ)
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)]
    [∀ i, MeasurableSingletonClass (A i)]
    (data : ∀ i, S i → A i) (hdata : ∀ i, Measurable (data i))
    (f : ∀ i, A i → ℝ) (hf : ∀ i a, f i a ∈ Icc (-1 : ℝ) 1) :
    let T := P.completeWithSenders seed state
    let left := μ.withDensity (fun x => ENNReal.ofReal (∏ i, (1 + f i (data i (state i x)))))
    let right := μ.withDensity (fun x => ENNReal.ofReal (∏ i, (1 - f i (data i (state i x)))))
    let leftSite (i : ι) := μ.withDensity (fun x => ENNReal.ofReal (1 + f i (data i (state i x))))
    let rightSite (i : ι) := μ.withDensity (fun x => ENNReal.ofReal (1 - f i (data i (state i x))))
    1 - transcriptAffinity (μ.map T) (left.map T) (right.map T) ≤
      ∑ i, (1 - transcriptAffinity (μ.map T) ((leftSite i).map T) ((rightSite i).map T)) := by
  have hT : Measurable (P.completeWithSenders seed state) := by
    apply Measurable.of_comap_le
    rw [P.completeWithSenders_comap seed state, P.complete_comap seed state]
    exact iSup_le fun k => (P.measurable_history seed state hseed hstate k).comap_le
  exact transcriptAffinity_product_midpoint (mΩ := mΩ) hT (fun i => (hstate i).comap_le)
    (P.posteriorFactors_completeWithSenders seed state hseed hstate hind hpublic)
    (fun i => data i ∘ state i) (fun i => (hdata i).comp (Measurable.of_comap_le le_rfl)) f hf

omit [Fintype ι] in
/-- TV is bounded by the Hellinger distance of two probability laws dominated
by the same finite reference. -/
theorem probabilityTV_le_hellinger {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hP : P ≪ μ) (hQ : Q ≪ μ) :
    (probabilityTV P Q).toReal ≤ Real.sqrt (2 - 2 * transcriptAffinity μ P Q) := by
  let p (x : Ω) := (P.rnDeriv μ x).toReal
  let q (x : Ω) := (Q.rnDeriv μ x).toReal
  let f (x : Ω) := Real.sqrt (p x)
  let g (x : Ω) := Real.sqrt (q x)
  have hf : MemLp f 2 μ := sqrt_rnDeriv_memLp (P := P)
  have hg : MemLp g 2 μ := sqrt_rnDeriv_memLp (P := Q)
  have hp : (fun x => f x ^ 2) = p := by
    funext x
    exact Real.sq_sqrt ENNReal.toReal_nonneg
  have hq : (fun x => g x ^ 2) = q := by
    funext x
    exact Real.sq_sqrt ENNReal.toReal_nonneg
  have hpI : Integrable p μ := Measure.integrable_toReal_rnDeriv
  have hqI : Integrable q μ := Measure.integrable_toReal_rnDeriv
  have hp1 : (∫ x, p x ∂μ) = 1 := by simpa [p] using Measure.integral_toReal_rnDeriv hP
  have hq1 : (∫ x, q x ∂μ) = 1 := by simpa [q] using Measure.integral_toReal_rnDeriv hQ
  let b := transcriptAffinity μ P Q
  have hfg : Integrable (fun x => f x * g x) μ := integrable_product_of_memLp_two hf hg
  have hb : (∫ x, f x * g x ∂μ) = b := by
    unfold b transcriptAffinity
    congr 1
    funext x
    exact (Real.sqrt_mul ENNReal.toReal_nonneg _).symm
  have hsum : (∫ x, (f x + g x)^2 ∂μ) = 2 + 2 * b := by
    simp_rw [add_sq]
    have htwice : Integrable (fun x => 2 * f x * g x) μ := by
      simpa only [← mul_assoc] using hfg.const_mul 2
    rw [integral_add (f := fun x => f x ^ 2 + 2 * f x * g x)
        (hf.integrable_sq.add htwice) hg.integrable_sq,
      integral_add hf.integrable_sq htwice, hp, hq, hp1, hq1]
    rw [show (fun x => 2 * f x * g x) = (fun x => 2 * (f x * g x)) by
      funext x
      exact mul_assoc _ _ _, integral_const_mul, hb]
    ring
  have hdiff : (∫ x, (f x - g x)^2 ∂μ) = 2 - 2 * b := by
    simp_rw [sub_sq]
    have htwice : Integrable (fun x => 2 * f x * g x) μ := by
      simpa only [← mul_assoc] using hfg.const_mul 2
    rw [integral_add (f := fun x => f x ^ 2 - 2 * f x * g x)
        (hf.integrable_sq.sub htwice) hg.integrable_sq,
      integral_sub hf.integrable_sq htwice, hp, hq, hp1, hq1]
    rw [show (fun x => 2 * f x * g x) = (fun x => 2 * (f x * g x)) by
      funext x
      exact mul_assoc _ _ _, integral_const_mul, hb]
    ring
  have hb1 : b ≤ 1 := by
    have hn := integral_nonneg (μ := μ) (f := fun x => (f x - g x) ^ 2) (fun x => sq_nonneg (f x - g x))
    linarith
  have hav : (∫ x, ‖p x - q x‖ ∂μ) ≤ 2 * Real.sqrt (2 - 2 * b) := by
    have hv := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ)
      (f := fun x => |f x - g x|) (g := fun x => f x + g x) Real.HolderConjugate.two_two
      (ae_of_all _ fun x => abs_nonneg (f x - g x))
      (ae_of_all _ fun x => add_nonneg (Real.sqrt_nonneg (p x)) (Real.sqrt_nonneg (q x)))
      (by simpa only [ENNReal.ofReal_ofNat, Real.norm_eq_abs, Pi.sub_apply] using (hf.sub hg).norm)
      (by
        rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num]
        change MemLp (f + g) 2 μ
        exact hf.add hg)
    norm_num [Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow] at hv
    rw [hdiff, hsum] at hv
    have he : (fun x => ‖p x - q x‖) = (fun x => |f x - g x| * (f x + g x)) := by
      funext x
      have he' : p x - q x = (f x - g x) * (f x + g x) := by
        rw [← congrFun hp x, ← congrFun hq x]
        ring
      rw [Real.norm_eq_abs, he', abs_mul, abs_of_nonneg
        (add_nonneg (Real.sqrt_nonneg (p x)) (Real.sqrt_nonneg (q x)))]
    rw [he]
    have hroot : Real.sqrt (2 + 2 * b) ≤ 2 := by
      calc
        Real.sqrt (2 + 2 * b) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by linarith)
        _ = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    exact hv.trans ((mul_le_mul_of_nonneg_left hroot (Real.sqrt_nonneg _)).trans_eq (mul_comm _ _))
  have hz : (∫ x, p x - q x ∂μ) = 0 := by rw [integral_sub hpI hqI, hp1, hq1, sub_self]
  have hEvent (B : Set Ω) (hB : MeasurableSet B) : |P.real B - Q.real B| ≤
      Real.sqrt (2 - 2 * b) := by
    rw [← Measure.setIntegral_toReal_rnDeriv hP B, ← Measure.setIntegral_toReal_rnDeriv hQ B,
      ← integral_sub hpI.integrableOn hqI.integrableOn]
    have hB' := abs_setIntegral_le_half_norm (fun x => p x - q x) (hpI.sub hqI) hz hB
    linarith
  have hTV : probabilityTV P Q ≤ ENNReal.ofReal (Real.sqrt (2 - 2 * b)) := by
    unfold probabilityTV
    exact iSup_le fun B => iSup_le fun hB => ENNReal.ofReal_le_ofReal (hEvent B hB)
  calc
    (probabilityTV P Q).toReal ≤ (ENNReal.ofReal (Real.sqrt (2 - 2 * b))).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hTV
    _ = _ := ENNReal.toReal_ofReal (Real.sqrt_nonneg _)

section ReferenceInvariance

variable {Y : Type*} [MeasurableSpace Y]

private theorem transcriptAffinity_refine {μ ν P Q : Measure Y}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hP : P ≪ μ) (hQ : Q ≪ μ) (hμ : μ ≪ ν) :
    transcriptAffinity μ P Q = transcriptAffinity ν P Q := by
  unfold transcriptAffinity
  let f : Y → ℝ := fun y => Real.sqrt ((P.rnDeriv μ y).toReal * (Q.rnDeriv μ y).toReal)
  change (∫ y, f y ∂μ) = _
  conv_lhs => rw [← Measure.withDensity_rnDeriv_eq _ _ hμ]
  rw [integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv _ _)
    (Measure.rnDeriv_lt_top _ _)]
  apply integral_congr_ae
  filter_upwards [Measure.rnDeriv_mul_rnDeriv (κ := ν) hP,
    Measure.rnDeriv_mul_rnDeriv (κ := ν) hQ] with y hp hq
  rw [← hp, ← hq, Pi.mul_apply, Pi.mul_apply, ENNReal.toReal_mul, ENNReal.toReal_mul]
  let b := (μ.rnDeriv ν y).toReal
  let c := (P.rnDeriv μ y).toReal
  let d := (Q.rnDeriv μ y).toReal
  change b * Real.sqrt (c * d) = Real.sqrt ((c * b) * (d * b))
  rw [show (c * b) * (d * b) = b ^ 2 * (c * d) by ring,
    Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq ENNReal.toReal_nonneg]

/-- The affinity of two finite measures is independent of the finite reference
that dominates both, including references that are not mutually absolutely continuous. -/
theorem transcriptAffinity_reference_eq {μ ν P Q : Measure Y}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hP : P ≪ μ) (hQ : Q ≪ μ) (hP' : P ≪ ν) (hQ' : Q ≪ ν) :
    transcriptAffinity μ P Q = transcriptAffinity ν P Q := by
  calc
    _ = transcriptAffinity (μ + ν) P Q :=
      transcriptAffinity_refine hP hQ (Measure.AbsolutelyContinuous.rfl.add_right _)
    _ = _ := (transcriptAffinity_refine hP' hQ'
      (Measure.AbsolutelyContinuous.rfl.add_right' _)).symm

end ReferenceInvariance

end PublicTranscript
end FormalDP
