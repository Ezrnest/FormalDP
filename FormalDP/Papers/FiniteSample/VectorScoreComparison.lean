import FormalDP.Papers.FiniteSample.VectorScore
import FormalDP.Privacy.ConditionalDefect
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! Independent-row score comparison with both additive defects. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace FormalDP

private theorem ofReal_defect_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (W : Ω → ℝ≥0∞) (hW : Measurable W) (hW1 : ∀ z, W z ≤ 1)
    (f : Ω → ℝ) (hf : Measurable f) (hf0 : ∀ z, 0 ≤ f z) (hi : Integrable f μ) :
    ENNReal.ofReal (∫ z, (W z).toReal * f z ∂μ) = ∫⁻ z, W z * ENNReal.ofReal (f z) ∂μ := by
  have hwt (z : Ω) : W z ≠ ⊤ := ne_of_lt ((hW1 z).trans_lt ENNReal.one_lt_top)
  have hI : Integrable (fun z => (W z).toReal * f z) μ := by
    refine hi.norm.mono' (hW.ennreal_toReal.mul hf).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun z => ?_
    rw [norm_mul, Real.norm_eq_abs (W z).toReal, abs_of_nonneg ENNReal.toReal_nonneg]
    have h : (W z).toReal ≤ 1 := by
      simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top (hW1 z)
    exact (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans_eq (one_mul _)
  rw [ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall fun z =>
    mul_nonneg ENNReal.toReal_nonneg (hf0 z))]
  apply lintegral_congr
  intro z
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hwt z)]

private theorem integrable_positivePart {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (f : Ω → ℝ) (hf : Measurable f) (hI : Integrable f μ) :
    Integrable (fun z => max 0 (f z)) μ := by
  refine hI.norm.mono' (measurable_const.max hf).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun z => ?_
  rw [Real.norm_of_nonneg (le_max_left _ _), Real.norm_eq_abs]
  exact max_le (abs_nonneg _) (le_abs_self _)

theorem abs_integral_le_sqrt_of_secondMoment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (f : Ω → ℝ) (hf : Measurable f) (hI : Integrable f μ)
    {R : ℝ} (hR : 0 ≤ R) (h2 : (∫⁻ z, ENNReal.ofReal (f z ^ 2) ∂μ) ≤ ENNReal.ofReal R) :
    (∫ z, |f z| ∂μ) ≤ Real.sqrt R := by
  let F := fun z => ENNReal.ofReal |f z|
  have hFm : Measurable F := (continuous_abs.measurable.comp hf).ennreal_ofReal
  have h :=
    ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hFm.aemeasurable
      (g := fun _ => 1) measurable_const.aemeasurable
  simp only [Pi.mul_apply, mul_one, ENNReal.rpow_two, one_pow, lintegral_const, measure_univ,
    ENNReal.one_rpow] at h
  have hs (z : Ω) : F z ^ (2 : ℕ) = ENNReal.ofReal (f z ^ 2) := by
    change (ENNReal.ofReal |f z|) ^ (2 : ℕ) = _
    rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  simp_rw [hs] at h
  have hi : Integrable (fun z => |f z|) μ := by simpa only [Real.norm_eq_abs] using hI.norm
  apply (ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).mp
  rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _ => abs_nonneg _),
    Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg hR (by norm_num)]
  exact h.trans (ENNReal.rpow_le_rpow h2 (by norm_num))

/-- The independent-row comparison with output-dependent weights in `[0,1]`.
The multiplicative cost uses the actual weighted first moments. Both
directions of the privacy defect retain the unweighted second-moment bound.
-/
theorem vectorSharedScore_weightedIndependentRows_integral_le
    {B Y : Type*} [MeasurableSpace B] [MeasurableSpace Y]
    [MeasurableSpace.CountableOrCountablyGenerated B Y] {d m : ℕ}
    (μ : Measure B) [IsProbabilityMeasure μ] (K : Kernel B Y) [IsMarkovKernel K]
    (L : Fin m → Kernel B Y) [∀ i, IsMarkovKernel (L i)]
    {c δ R V : ℝ} (hc : 1 ≤ c) (hδ : 0 ≤ δ) (hR : 0 ≤ R) (hV : 0 ≤ V)
    (hforward : ∀ i x (A : Set Y), MeasurableSet A → K x A ≤ ENNReal.ofReal c * L i x A + ENNReal.ofReal δ)
    (hreverse : ∀ i x (A : Set Y), MeasurableSet A → L i x A ≤ ENNReal.ofReal c * K x A + ENNReal.ofReal δ)
    (Z : B → (E d →L[ℝ] E m)) (hZ : Measurable Z)
    (U : B × Y → E d) (hU : Measurable U)
    (hUm : (∫⁻ z, ENNReal.ofReal (‖U z‖ ^ 2) ∂(μ ⊗ₘ K)) ≤ ENNReal.ofReal R)
    (hZm : (∫⁻ x, ENNReal.ofReal (‖Z x‖ ^ 2) ∂μ) ≤ ENNReal.ofReal V)
    (w : Fin m → B × Y → ℝ)
    (hw01 : ∀ i z, w i z ∈ Set.Icc 0 1)
    (hTm : ∀ i : Fin m, Measurable (fun z : B × Y => w i z * Z z.1 (U z) i))
    (hTik : ∀ i : Fin m, Integrable (fun z : B × Y => w i z * Z z.1 (U z) i) (μ ⊗ₘ K))
    (hTil : ∀ i : Fin m, Integrable (fun z : B × Y => w i z * Z z.1 (U z) i) (μ ⊗ₘ L i))
    (hT0 : ∀ i : Fin m, (∫ z, w i z * Z z.1 (U z) i ∂(μ ⊗ₘ L i)) = 0)
    (hT2 : ∀ i : Fin m, (∫⁻ z, ENNReal.ofReal ((w i z * Z z.1 (U z) i) ^ 2) ∂(μ ⊗ₘ L i)) ≤ ENNReal.ofReal R) :
    (∑ i : Fin m, ∫ z, w i z * Z z.1 (U z) i ∂(μ ⊗ₘ K)) ≤
      (c - 1) * (∑ i : Fin m, ∫ z, |w i z * Z z.1 (U z) i| ∂(μ ⊗ₘ L i)) +
      ((m : ℝ) * Real.sqrt δ + Real.sqrt ((m : ℝ) * δ * V)) * Real.sqrt R := by
  let a := fun _ : B => ENNReal.ofReal c
  let b := fun _ : B => ENNReal.ofReal δ
  let T := fun (i : Fin m) (z : B × Y) => w i z * Z z.1 (U z) i
  let W := fun i => kernelDefectWeight K (L i) a
  let Wr := fun i => kernelDefectWeight (L i) K a
  let F := fun i => ∫ z, (W i z).toReal * max 0 (T i z) ∂(μ ⊗ₘ K)
  let G := fun i => ∫ z, (Wr i z).toReal * max 0 (-T i z) ∂(μ ⊗ₘ L i)
  have hF0 (i : Fin m) : 0 ≤ F i := integral_nonneg (fun _ => mul_nonneg ENNReal.toReal_nonneg (le_max_left _ _))
  have hFform (i : Fin m) : ENNReal.ofReal (F i) =
      ∫⁻ z, W i z * ENNReal.ofReal (max 0 (T i z)) ∂(μ ⊗ₘ K) :=
    ofReal_defect_integral _ _ (kernelDefectWeight_measurable _ _ _ measurable_const)
      (kernelDefectWeight_le_one _ _ _) _ (measurable_const.max (hTm i))
      (fun _ => le_max_left _ _) (integrable_positivePart _ (hTm i) (hTik i))
  have hGform (i : Fin m) : ENNReal.ofReal (G i) =
      ∫⁻ z, Wr i z * ENNReal.ofReal (max 0 (-T i z)) ∂(μ ⊗ₘ L i) :=
    ofReal_defect_integral _ _ (kernelDefectWeight_measurable _ _ _ measurable_const)
      (kernelDefectWeight_le_one _ _ _) _ (measurable_const.max (hTm i).neg)
      (fun _ => le_max_left _ _) (integrable_positivePart _ (hTm i).neg (hTil i).neg)
  have hhalf : 0 ≤ (1 / 2 : ℝ) := by norm_num
  have hG (i : Fin m) : G i ≤ Real.sqrt δ * Real.sqrt R := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [hGform, ENNReal.ofReal_mul (Real.sqrt_nonneg δ)]
    simp only [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg hδ hhalf,
      ← ENNReal.ofReal_rpow_of_nonneg hR hhalf]
    have h := kernelDefectWeight_compProd_lintegral_mul_le (L i) K a b measurable_const
      (fun _ => ENNReal.ofReal_ne_top) (hreverse i) μ (fun z => ENNReal.ofReal (max 0 (-T i z)))
      ((measurable_const.max (hTm i).neg).ennreal_ofReal)
    simp only [b, lintegral_const, measure_univ, mul_one] at h
    refine h.trans (mul_le_mul_right (ENNReal.rpow_le_rpow ?_ hhalf) _)
    refine (lintegral_mono fun z => ?_).trans (hT2 i)
    rw [← ENNReal.ofReal_pow (le_max_left _ _)]
    apply ENNReal.ofReal_le_ofReal
    have hmax : max 0 (-T i z) ≤ |T i z| := max_le (abs_nonneg _) (neg_le_abs _)
    exact ((sq_le_sq₀ (le_max_left _ _) (abs_nonneg _)).mpr hmax).trans_eq (sq_abs _)
  have hFsum : (∑ i, F i) ≤ Real.sqrt R * Real.sqrt ((m : ℝ) * δ * V) := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hF0 i)]
    simp_rw [hFform]
    rw [← lintegral_finsetSum _ (f := fun i z => W i z * ENNReal.ofReal (max 0 (T i z)))
      (fun i _ => (kernelDefectWeight_measurable K (L i) a measurable_const).mul
        ((measurable_const.max (hTm i)).ennreal_ofReal))]
    have h := vectorSharedScore_expected_weighted_rows μ K L (fun _ => a) (fun _ => b)
      (fun _ => measurable_const) (fun _ => measurable_const) (fun _ _ => ENNReal.ofReal_ne_top)
      hforward Z hZ U hU
    refine (le_trans (lintegral_mono fun z => Finset.sum_le_sum fun i _ => ?_) h).trans ?_
    · apply mul_le_mul_right
      apply ENNReal.ofReal_le_ofReal
      apply max_le (le_max_left _ _)
      rcases le_total 0 (Z z.1 (U z) i) with hpos | hneg
      · exact (mul_le_of_le_one_left hpos (hw01 i z).2).trans (le_max_right _ _)
      · exact (mul_nonpos_of_nonneg_of_nonpos (hw01 i z).1 hneg).trans (le_max_left _ _)
    rw [ENNReal.ofReal_mul (Real.sqrt_nonneg R)]
    simp only [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg hR hhalf,
      ← ENNReal.ofReal_rpow_of_nonneg (show 0 ≤ (m : ℝ) * δ * V by positivity) hhalf]
    apply mul_le_mul'
    · exact ENNReal.rpow_le_rpow hUm hhalf
    · apply ENNReal.rpow_le_rpow _ hhalf
      simp only [b, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hm : Measurable (fun x => ENNReal.ofReal (‖Z x‖ ^ 2)) :=
        (hZ.norm.pow_const _).ennreal_ofReal
      rw [lintegral_mul_const _ hm, mul_comm _ ((m : ℝ≥0∞) * ENNReal.ofReal δ)]
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (m : ℝ) * δ),
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      exact mul_le_mul_right hZm _
  have hbound (i : Fin m) : (∫ z, T i z ∂(μ ⊗ₘ K)) ≤
      (c - 1) * (∫ z, |T i z| ∂(μ ⊗ₘ L i)) + F i + Real.sqrt δ * Real.sqrt R := by
    have hp := kernelDefectWeight_compProd_signed_integral_sub_le μ K (L i) c hc
      (T i) (hTm i) (hTik i) (hTil i)
    rw [hT0 i, sub_zero] at hp
    have hg := hG i
    change _ ≤ (c - 1) * (∫ z, |T i z| ∂(μ ⊗ₘ L i)) + F i + G i at hp
    linarith only [hp, hg]
  calc
    _ ≤ ∑ i, ((c - 1) * (∫ z, |T i z| ∂(μ ⊗ₘ L i)) + F i + Real.sqrt δ * Real.sqrt R) :=
      Finset.sum_le_sum fun i _ => hbound i
    _ = (c - 1) * (∑ i, ∫ z, |T i z| ∂(μ ⊗ₘ L i)) + ∑ i, F i +
        (m : ℝ) * (Real.sqrt δ * Real.sqrt R) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Finset.mul_sum]
    _ ≤ _ := by nlinarith only [hFsum]




/-- The complete independent-row score upper comparison. The comparison
outputs have zero score means and directional second moments at most R.
Both the common-error forward term and the individual reverse terms are included. -/
theorem vectorSharedScore_independentRows_integral_le
    {B Y : Type*} [MeasurableSpace B] [MeasurableSpace Y]
    [MeasurableSpace.CountableOrCountablyGenerated B Y] {d m : ℕ}
    (μ : Measure B) [IsProbabilityMeasure μ] (K : Kernel B Y) [IsMarkovKernel K]
    (L : Fin m → Kernel B Y) [∀ i, IsMarkovKernel (L i)]
    {c δ R V : ℝ} (hc : 1 ≤ c) (hδ : 0 ≤ δ) (hR : 0 ≤ R) (hV : 0 ≤ V)
    (hforward : ∀ i x (A : Set Y), MeasurableSet A → K x A ≤ ENNReal.ofReal c * L i x A + ENNReal.ofReal δ)
    (hreverse : ∀ i x (A : Set Y), MeasurableSet A → L i x A ≤ ENNReal.ofReal c * K x A + ENNReal.ofReal δ)
    (Z : B → (E d →L[ℝ] E m)) (hZ : Measurable Z)
    (U : B × Y → E d) (hU : Measurable U)
    (hUm : (∫⁻ z, ENNReal.ofReal (‖U z‖ ^ 2) ∂(μ ⊗ₘ K)) ≤ ENNReal.ofReal R)
    (hZm : (∫⁻ x, ENNReal.ofReal (‖Z x‖ ^ 2) ∂μ) ≤ ENNReal.ofReal V)
    (hTm : ∀ i : Fin m, Measurable (fun z : B × Y => Z z.1 (U z) i))
    (hTik : ∀ i : Fin m, Integrable (fun z : B × Y => Z z.1 (U z) i) (μ ⊗ₘ K))
    (hTil : ∀ i : Fin m, Integrable (fun z : B × Y => Z z.1 (U z) i) (μ ⊗ₘ L i))
    (hT0 : ∀ i : Fin m, (∫ z, Z z.1 (U z) i ∂(μ ⊗ₘ L i)) = 0)
    (hT2 : ∀ i : Fin m, (∫⁻ z, ENNReal.ofReal ((Z z.1 (U z) i) ^ 2) ∂(μ ⊗ₘ L i)) ≤ ENNReal.ofReal R) :
    (∑ i : Fin m, ∫ z, Z z.1 (U z) i ∂(μ ⊗ₘ K)) ≤
      ((m : ℝ) * (c - 1 + Real.sqrt δ) + Real.sqrt ((m : ℝ) * δ * V)) * Real.sqrt R := by
  have hw := vectorSharedScore_weightedIndependentRows_integral_le μ K L hc hδ hR hV
    hforward hreverse Z hZ U hU hUm hZm (fun _ _ => 1)
    (fun _ _ => ⟨zero_le_one, le_rfl⟩)
    (by simpa only [one_mul] using hTm) (by simpa only [one_mul] using hTik)
    (by simpa only [one_mul] using hTil) (by simpa only [one_mul] using hT0)
    (by simpa only [one_mul] using hT2)
  simp only [one_mul] at hw
  refine hw.trans ?_
  have hsum : (∑ i : Fin m, ∫ z, |Z z.1 (U z) i| ∂(μ ⊗ₘ L i)) ≤
      (m : ℝ) * Real.sqrt R := by
    calc
      _ ≤ ∑ _i : Fin m, Real.sqrt R := Finset.sum_le_sum fun i _ =>
        abs_integral_le_sqrt_of_secondMoment _ (hTm i) (hTil i) hR (hT2 i)
      _ = _ := by simp [nsmul_eq_mul]
  nlinarith only [mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hc)]

/-- Nonnegative score above the given measurable threshold. -/
def vectorSharedScoreTail (c t : ℝ) : ℝ≥0∞ := if c < t then ENNReal.ofReal t else 0

theorem vectorSharedScoreTail_measurable {Ω : Type*} [MeasurableSpace Ω] {c t : Ω → ℝ}
    (hc : Measurable c) (ht : Measurable t) :
    Measurable (fun z => vectorSharedScoreTail (c z) (t z)) :=
  ht.ennreal_ofReal.ite (measurableSet_lt hc ht) measurable_const

/-- The one-sided conditional privacy comparison splits the positive score
into its threshold, its multiplicatively weighted comparison tail, and the
combined matrix bound for all forward additive defects. -/
theorem vectorSharedScore_truncatedRows_lintegral_le
    {B Y : Type*} [MeasurableSpace B] [MeasurableSpace Y]
    [MeasurableSpace.CountableOrCountablyGenerated B Y] {d m : ℕ}
    (μ : Measure B) [SFinite μ] (K : Kernel B Y) [IsFiniteKernel K]
    (L : Fin m → Kernel B Y) [∀ i, IsFiniteKernel (L i)]
    (a b : Fin m → B → ℝ≥0∞) (ha : ∀ i, Measurable (a i)) (hb : ∀ i, Measurable (b i))
    (hat : ∀ i x, a i x ≠ ⊤)
    (hDP : ∀ i x (A : Set Y), MeasurableSet A → K x A ≤ a i x * L i x A + b i x)
    (Z : B → (E d →L[ℝ] E m)) (hZ : Measurable Z)
    (U : B × Y → E d) (hU : Measurable U) (u : ℝ)
    (hS : ∀ i : Fin m, Measurable (fun z : B × Y => Z z.1 (U z) i)) :
    (∑ i, ∫⁻ z, ENNReal.ofReal (Z z.1 (U z) i) ∂(μ ⊗ₘ K)) ≤
      (m : ℝ≥0∞) * (∫⁻ z, ENNReal.ofReal (u * ‖U z‖) ∂(μ ⊗ₘ K)) +
      (∑ i, ∫⁻ z, a i z.1 * vectorSharedScoreTail (u * ‖U z‖) (Z z.1 (U z) i) ∂(μ ⊗ₘ L i)) +
      (∫⁻ z, ENNReal.ofReal (‖U z‖ ^ 2) ∂(μ ⊗ₘ K)) ^ (1 / 2 : ℝ) *
        (∫⁻ x, ENNReal.ofReal (‖Z x‖ ^ 2) * ∑ i, b i x ∂μ) ^ (1 / 2 : ℝ) := by
  let C : B × Y → ℝ := fun z => u * ‖U z‖
  let S (i : Fin m) (z : B × Y) := Z z.1 (U z) i
  let F (i : Fin m) (z : B × Y) := vectorSharedScoreTail (C z) (S i z)
  let W (i : Fin m) (z : B × Y) := kernelDefectWeight K (L i) (a i) z
  have hC : Measurable C := measurable_const.mul hU.norm
  have hF (i : Fin m) : Measurable (F i) := vectorSharedScoreTail_measurable hC (hS i)
  have hW (i : Fin m) : Measurable (W i) := kernelDefectWeight_measurable K (L i) (a i) (ha i)
  have htail (i : Fin m) :
      (∫⁻ z, F i z ∂(μ ⊗ₘ K)) ≤ (∫⁻ z, a i z.1 * F i z ∂(μ ⊗ₘ L i)) +
        ∫⁻ z, W i z * ENNReal.ofReal (max 0 (S i z)) ∂(μ ⊗ₘ K) := by
    have hAF : Measurable (fun z : B × Y => a i z.1 * F i z) :=
      ((ha i).comp measurable_fst).mul (hF i)
    rw [Measure.lintegral_compProd (hF i), Measure.lintegral_compProd hAF,
      Measure.lintegral_compProd (f := fun z => W i z * ENNReal.ofReal (max 0 (S i z)))
        ((hW i).mul (measurable_const.max (hS i)).ennreal_ofReal)]
    have hfirst (x : B) : Measurable (fun y => F i (x, y)) :=
      (hF i).comp measurable_prodMk_left
    have hMF (x : B) :
        (∫⁻ y, a i x * F i (x, y) ∂L i x) = a i x * ∫⁻ y, F i (x, y) ∂L i x :=
      lintegral_const_mul _ (hfirst x)
    simp_rw [hMF]
    have hm : Measurable (fun x => a i x * ∫⁻ y, F i (x,y) ∂L i x) :=
      (ha i).mul ((hF i).lintegral_kernel_prod_right')
    rw [← lintegral_add_left hm]
    apply lintegral_mono
    intro x
    refine (lintegral_le_mul_add_kernelDefectWeight K (L i) (a i) (ha i) x
      (fun y => F i (x, y)) (hfirst x)).trans (add_le_add le_rfl ?_)
    apply lintegral_mono
    intro y
    apply mul_le_mul_right
    unfold F vectorSharedScoreTail
    split
    · exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
    · exact bot_le
  have hscore (i : Fin m) :
      (∫⁻ z, ENNReal.ofReal (S i z) ∂(μ ⊗ₘ K)) ≤
        (∫⁻ z, ENNReal.ofReal (C z) ∂(μ ⊗ₘ K)) +
        (∫⁻ z, a i z.1 * F i z ∂(μ ⊗ₘ L i)) +
        ∫⁻ z, W i z * ENNReal.ofReal (max 0 (S i z)) ∂(μ ⊗ₘ K) := by
    have hpoint (z : B × Y) : ENNReal.ofReal (S i z) ≤ ENNReal.ofReal (C z) + F i z := by
      unfold F vectorSharedScoreTail
      split
      · exact le_add_of_nonneg_left (by positivity)
      · simpa only [add_zero] using ENNReal.ofReal_le_ofReal (le_of_not_gt (by assumption))
    refine (lintegral_mono hpoint).trans ?_
    rw [lintegral_add_left hC.ennreal_ofReal, add_assoc]
    exact add_le_add le_rfl (htail i)
  refine (Finset.sum_le_sum fun i _ => hscore i).trans ?_
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  apply add_le_add le_rfl
  rw [← lintegral_finsetSum _ (f := fun i z => W i z * ENNReal.ofReal (max 0 (S i z)))
    (fun i _ => (hW i).mul (measurable_const.max (hS i)).ennreal_ofReal)]
  exact vectorSharedScore_expected_weighted_rows μ K L a b ha hb hat hDP Z hZ U hU


/-- Real signed-score form of the threshold comparison. The tail sum and the
input-weighted matrix moment can be bounded directly in the nonnegative integral. -/
theorem vectorSharedScore_truncatedRows_integral_le
    {B Y : Type*} [MeasurableSpace B] [MeasurableSpace Y]
    [MeasurableSpace.CountableOrCountablyGenerated B Y] {d m : ℕ}
    (μ : Measure B) [IsProbabilityMeasure μ] (K : Kernel B Y) [IsMarkovKernel K]
    (L : Fin m → Kernel B Y) [∀ i, IsMarkovKernel (L i)]
    (a b : Fin m → B → ℝ≥0∞) (ha : ∀ i, Measurable (a i)) (hb : ∀ i, Measurable (b i))
    (hat : ∀ i x, a i x ≠ ⊤)
    (hDP : ∀ i x (A : Set Y), MeasurableSet A → K x A ≤ a i x * L i x A + b i x)
    (Z : B → (E d →L[ℝ] E m)) (hZ : Measurable Z)
    (U : B × Y → E d) (hU : Measurable U)
    {u R T V : ℝ} (hu : 0 ≤ u) (hR : 0 ≤ R) (hT : 0 ≤ T) (hV : 0 ≤ V)
    (hS : ∀ i : Fin m, Measurable (fun z : B × Y => Z z.1 (U z) i))
    (hSi : ∀ i : Fin m, Integrable (fun z : B × Y => Z z.1 (U z) i) (μ ⊗ₘ K))
    (hUm : (∫⁻ z, ENNReal.ofReal (‖U z‖ ^ 2) ∂(μ ⊗ₘ K)) ≤ ENNReal.ofReal R)
    (hTail : (∑ i, ∫⁻ z, a i z.1 * vectorSharedScoreTail (u * ‖U z‖)
      (Z z.1 (U z) i) ∂(μ ⊗ₘ L i)) ≤ ENNReal.ofReal T)
    (hZb : (∫⁻ x, ENNReal.ofReal (‖Z x‖ ^ 2) * ∑ i, b i x ∂μ) ≤ ENNReal.ofReal V) :
    (∑ i : Fin m, ∫ z, Z z.1 (U z) i ∂(μ ⊗ₘ K)) ≤
      (m : ℝ) * u * Real.sqrt R + T + Real.sqrt R * Real.sqrt V := by
  let S (i : Fin m) (z : B × Y) := Z z.1 (U z) i
  let G (i : Fin m) (z : B × Y) := max 0 (S i z)
  have hG0 (i : Fin m) (z : B × Y) : 0 ≤ G i z := le_max_left _ _
  have hGi (i : Fin m) : Integrable (G i) (μ ⊗ₘ K) :=
    integrable_positivePart _ (hS i) (hSi i)
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hNorm : (∫⁻ z, ENNReal.ofReal ‖U z‖ ∂(μ ⊗ₘ K)) ≤ ENNReal.ofReal (Real.sqrt R) := by
    let F := fun z : B × Y => ENNReal.ofReal ‖U z‖
    have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ ⊗ₘ K)
      Real.HolderConjugate.two_two hU.norm.ennreal_ofReal.aemeasurable
      (g := fun _ => 1) measurable_const.aemeasurable
    change (∫⁻ z, F z * 1 ∂(μ ⊗ₘ K)) ≤ _ at hH
    simp only [mul_one, ENNReal.rpow_two, one_pow, lintegral_const, measure_univ,
      ENNReal.one_rpow] at hH
    have hPow : ∀ z, F z ^ (2 : ℕ) = ENNReal.ofReal (‖U z‖ ^ 2) :=
      fun z => (ENNReal.ofReal_pow (norm_nonneg _) _).symm
    simp_rw [← hPow] at hUm
    rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg hR hhalf]
    exact hH.trans (ENNReal.rpow_le_rpow hUm hhalf)
  have hThreshold : (∫⁻ z, ENNReal.ofReal (u * ‖U z‖) ∂(μ ⊗ₘ K)) ≤
      ENNReal.ofReal (u * Real.sqrt R) := by
    simp_rw [ENNReal.ofReal_mul hu]
    rw [lintegral_const_mul _ hU.norm.ennreal_ofReal]
    exact mul_le_mul_right hNorm _
  have hUpper := vectorSharedScore_truncatedRows_lintegral_le μ K L a b ha hb hat hDP Z hZ U hU u hS
  calc
    _ ≤ ∑ i : Fin m, ∫ z, G i z ∂(μ ⊗ₘ K) :=
      Finset.sum_le_sum fun i _ => integral_mono (hSi i) (hGi i) (fun _ => le_max_right _ _)
    _ ≤ _ := by
      apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => integral_nonneg (hG0 i))]
      simp_rw [ofReal_integral_eq_lintegral_ofReal (hGi _)
        (Filter.Eventually.of_forall (hG0 _))]
      have hg (i : Fin m) (z : B × Y) : ENNReal.ofReal (G i z) = ENNReal.ofReal (S i z) := by
        unfold G
        by_cases hz : 0 ≤ S i z
        · rw [max_eq_right hz]
        · rw [max_eq_left (le_of_not_ge hz), ENNReal.ofReal_zero,
            ENNReal.ofReal_eq_zero.mpr (le_of_not_ge hz)]
      simp_rw [hg]
      refine hUpper.trans ?_
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) hT,
        show (m : ℝ) * u * Real.sqrt R = (m : ℝ) * (u * Real.sqrt R) by ring,
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ENNReal.ofReal_mul (Real.sqrt_nonneg R)]
      refine add_le_add (add_le_add (mul_le_mul_right hThreshold _) hTail) ?_
      simp only [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg hR hhalf,
        ← ENNReal.ofReal_rpow_of_nonneg hV hhalf]
      exact mul_le_mul' (ENNReal.rpow_le_rpow hUm hhalf) (ENNReal.rpow_le_rpow hZb hhalf)

end FormalDP
