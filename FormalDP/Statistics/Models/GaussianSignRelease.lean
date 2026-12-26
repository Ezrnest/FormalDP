import FormalDP.Statistics.Models.LogisticSignLikelihood
import FormalDP.Statistics.Models.GaussianPriorScore
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MapComap
import FormalDP.Probability.IID
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-! Tail-transfer identity for a Gaussian latent vector, signs, and a randomized output. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal RealInnerProductSpace
namespace FormalDP

variable {ι : Type*} [Fintype ι] {p : ℕ}

/-- Independent signs with measurable coordinatewise logistic parameters. -/
def logisticSignKernel {X : Type*} [MeasurableSpace X] (l : X → ι → ℝ)
    (hl : Measurable l) : Kernel X (ι → Bool) where
  toFun x := logisticSignProductLaw (l x)
  measurable' := by
    classical
    apply Measure.measurable_of_measurable_coe _ (fun A _ => ?_)
    let s := (Set.toFinite A).toFinset
    have hs : (↑s : Set (ι → Bool)) = A := by simp [s]
    rw [← hs]
    simp_rw [← sum_measure_singleton]
    refine Finset.measurable_fun_sum _ (fun b _ => ?_)
    have he (x : X) :
        logisticSignProductLaw (l x) {b} =
          ENNReal.ofReal (∏ i, logisticSignLikelihood (b i) (l x i)) := by
      haveI : IsProbabilityMeasure (logisticSignProductLaw (l x)) := by
        unfold logisticSignProductLaw
        infer_instance
      rw [← logisticSignProductLaw_mass]
      exact (ofReal_measureReal (measure_ne_top _ _)).symm
    simp_rw [he]
    refine (Finset.measurable_fun_prod _ (fun i _ => ?_)).ennreal_ofReal
    have h : Continuous (logisticSignLikelihood (b i)) :=
      continuous_iff_continuousAt.mpr fun t => (logisticSignLikelihood_hasDerivAt (b i) t).continuousAt
    exact h.measurable.comp ((measurable_pi_apply i).comp hl)

private instance {X : Type*} [MeasurableSpace X] (l : X → ι → ℝ)
    (hl : Measurable l) : IsMarkovKernel (logisticSignKernel l hl) := by
  constructor
  intro x
  change IsProbabilityMeasure (logisticSignProductLaw (l x))
  unfold logisticSignProductLaw
  infer_instance

/-- Sign data sampled independently conditional on the Gaussian latent vector. -/
def gaussianLogisticSignKernel (offset slope : ι → ℝ) (coord : ι → Fin p) :
    Kernel (E p) (ι → Bool) :=
  logisticSignKernel (gaussianLogisticSignParameter offset slope coord) (by
    apply Measurable.of_eval
    intro i
    unfold gaussianLogisticSignParameter
    fun_prop)

instance (offset slope : ι → ℝ) (coord : ι → Fin p) :
    IsMarkovKernel (gaussianLogisticSignKernel offset slope coord) := by
  unfold gaussianLogisticSignKernel
  infer_instance

private theorem integral_finSigns_release [DecidableEq ι] {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (S : Kernel X (ι → Bool)) [IsMarkovKernel S]
    (K : Kernel (ι → Bool) Y) [IsMarkovKernel K]
    {f : (X × (ι → Bool)) × Y → ℝ} (hf : Measurable f)
    {D : X → ℝ} (hD : Integrable D μ)
    (hbound : ∀ z : (X × (ι → Bool)) × Y, ‖f z‖ ≤ D z.1.1) :
    (∫ z, f z ∂((μ ⊗ₘ S) ⊗ₘ K.comap Prod.snd measurable_snd)) =
      ∑ b : ι → Bool, ∫ y, ∫ h, (S h).real {b} * f ((h,b),y) ∂μ ∂K b := by
  let K' : Kernel (X × (ι → Bool)) Y := K.comap Prod.snd measurable_snd
  let Q := (μ ⊗ₘ S) ⊗ₘ K'
  have hQmap : MeasurePreserving (fun z : (X × (ι → Bool)) × Y => z.1.1) Q μ := by
    refine ⟨by fun_prop, ?_⟩
    change Q.map (Prod.fst ∘ Prod.fst) = μ
    rw [← Measure.map_map measurable_fst measurable_fst]
    change Q.fst.fst = μ
    simp [Q, Measure.fst_compProd]
  have hfi : Integrable f Q :=
    (hQmap.integrable_comp_of_integrable hD).mono' hf.aestronglyMeasurable
      (Eventually.of_forall hbound)
  have hfi1 : Integrable (fun z : X × (ι → Bool) => ∫ y, f (z,y) ∂K' z) (μ ⊗ₘ S) :=
    hfi.integral_compProd
  rw [Measure.integral_compProd hfi, Measure.integral_compProd hfi1]
  change (∫ h, ∫ b, ∫ y, f ((h,b),y) ∂K b ∂S h ∂μ) = _
  have hsum (h : X) :
      (∫ b, ∫ y, f ((h,b),y) ∂K b ∂S h) = ∑ b : ι → Bool, (S h).real {b} *
        (∫ y, f ((h,b),y) ∂K b) := by
    rw [integral_fintype Integrable.of_finite]
    simp only [smul_eq_mul]
  simp_rw [hsum, ← integral_const_mul]
  let L := fun (b : ι → Bool) (w : X × Y) => (S w.1).real {b} * f ((w.1,b),w.2)
  have hLi (b : ι → Bool) : Integrable (L b) (μ.prod (K b)) := by
    refine (measurePreserving_fst.integrable_comp_of_integrable hD).mono' ?_ ?_
    · apply Measurable.aestronglyMeasurable
      unfold L Measure.real
      exact ((S.measurable_coe (measurableSet_singleton b)).comp measurable_fst).ennreal_toReal.mul
        (hf.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd))
    · refine Eventually.of_forall fun w => ?_
      have hmass₀ : 0 ≤ (S w.1).real {b} := ENNReal.toReal_nonneg
      have hmass₁ : (S w.1).real {b} ≤ 1 := measureReal_le_one
      unfold L
      rw [norm_mul, Real.norm_of_nonneg hmass₀]
      exact (mul_le_mul_of_nonneg_right hmass₁ (norm_nonneg _)).trans (by simpa using hbound ((w.1,b),w.2))
  change (∫ h, ∑ b : ι → Bool, ∫ y, L b (h,y) ∂K b ∂μ) = _
  rw [integral_finsetSum _ (fun b _ => (hLi b).integral_prod_left)]
  apply Finset.sum_congr rfl
  intro b _
  exact (integral_prod _ (hLi b)).symm.trans (integral_prod_symm _ (hLi b))

set_option maxHeartbeats 750000 in
/-- Conditional on the fixed offsets and labels, the exact Gaussian threshold
identity holds on the actual law of latent Gaussian vector, signs and
randomized estimator output. The score direction may depend measurably on that
output. -/
theorem stdGaussian_logisticSign_tailTransfer_release {Y : Type*} [MeasurableSpace Y]
    (T : ℝ) (offset slope : ι → ℝ) (coord : ι → Fin p)
    (K : Kernel (ι → Bool) Y) [IsMarkovKernel K] (U : Y → E p) (hU : Measurable U)
    {C : ℝ} (hC : ∀ y, ‖U y‖ ≤ C) :
    let μ := stdGaussian (E p)
    let S := gaussianLogisticSignKernel offset slope coord
    let P := (μ ⊗ₘ S) ⊗ₘ K.comap Prod.snd measurable_snd
    let z := fun q : (E p × (ι → Bool)) × Y => ⟪U q.2, q.1.1⟫ / ‖U q.2‖
    (∫ q, ‖U q.2‖ * (max 0 (z q - T) - ∫ x, max 0 (x - T) ∂gaussianReal 0 1) ∂P) =
      ∫ q, standardNormalHingeStein T (z q) *
        gaussianLogisticSignScore offset slope coord q.1.2 (U q.2) q.1.1 ∂P := by
  classical
  dsimp only
  let μ := stdGaussian (E p)
  let S := gaussianLogisticSignKernel offset slope coord
  let P := (μ ⊗ₘ S) ⊗ₘ K.comap Prod.snd measurable_snd
  let Q := (E p × (ι → Bool)) × Y
  let z := fun q : Q => ⟪U q.2, q.1.1⟫ / ‖U q.2‖
  let m := ∫ x, max 0 (x - T) ∂gaussianReal 0 1
  let F := fun q : Q => ‖U q.2‖ * (max 0 (z q - T) - m)
  let G := fun q : Q => standardNormalHingeStein T (z q) *
    gaussianLogisticSignScore offset slope coord q.1.2 (U q.2) q.1.1
  have hnn (y : Y) : 0 ≤ ‖U y‖ := norm_nonneg _
  have hzabs (q : Q) : |z q| ≤ ‖q.1.1‖ := by
    by_cases h : ‖U q.2‖ = 0
    · simp [z, h]
    · unfold z
      rw [abs_div, abs_of_nonneg (hnn q.2)]
      exact (div_le_iff₀ (lt_of_le_of_ne (hnn q.2) (Ne.symm h))).2
        (by simpa only [mul_comm] using abs_real_inner_le_norm (U q.2) q.1.1)
  have hU' := hU.comp (measurable_snd : Measurable (fun q : Q => q.2))
  have hH := (measurable_fst.comp measurable_fst : Measurable (fun q : Q => q.1.1))
  have hz : Measurable z :=
    (continuous_inner.measurable.comp (hU'.prodMk hH)).div hU'.norm
  have hF : Measurable F :=
    hU'.norm.mul ((measurable_const.max (hz.sub measurable_const)).sub measurable_const)
  have hg (i : ι) : Measurable (fun q : Q => gaussianLogisticSignParameter offset slope coord q.1.1 i) := by
    unfold gaussianLogisticSignParameter
    fun_prop
  have htan : Measurable Real.tanh := by
    have ht : Real.tanh = fun x => Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
    rw [ht]
    fun_prop
  have hscore : Measurable (fun q : Q => gaussianLogisticSignScore offset slope coord q.1.2 (U q.2) q.1.1) := by
    unfold gaussianLogisticSignScore
    apply Finset.measurable_fun_sum
    intro i _
    have hb : Measurable (fun b : ι → Bool => logisticSignValue (b i)) :=
      (measurable_of_finite _ : Measurable logisticSignValue).comp (measurable_pi_apply i)
    apply ((hb.comp (measurable_snd.comp measurable_fst)).sub (htan.comp (hg i))).mul
    fun_prop
  have hG : Measurable G := by
    unfold G
    exact ((continuous_standardNormalHingeStein T).measurable.comp hz).mul hscore
  let D := fun h : E p => C * (‖h‖ + |T| + |m|)
  have hD : Integrable D μ := by
    exact ((IsGaussian.integrable_id (μ := μ)).norm.add (integrable_const |T|) |>.add
      (integrable_const |m|)).const_mul C
  have hFb (q : Q) : ‖F q‖ ≤ D q.1.1 := by
    have hC' : 0 ≤ C := (hnn q.2).trans (hC q.2)
    unfold F D
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hnn q.2), Real.norm_eq_abs]
    have hb : |max 0 (z q - T) - m| ≤ ‖q.1.1‖ + |T| + |m| := by
      refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
      rw [abs_of_nonneg (le_max_left _ _)]
      apply max_le (by positivity)
      exact (le_abs_self _).trans (((abs_sub _ _).trans (add_le_add (hzabs q) le_rfl)))
    exact mul_le_mul (hC q.2) hb (abs_nonneg _) hC'
  let M := ∑ i, 2 * |slope i| * C
  have hGb (q : Q) : ‖G q‖ ≤ M := by
    unfold G
    rw [norm_mul, Real.norm_of_nonneg (standardNormalHingeStein_bounds T _).1, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_right (standardNormalHingeStein_bounds T _).2 (abs_nonneg _)).trans ?_
    rw [one_mul]
    unfold gaussianLogisticSignScore M
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_mul]
    have hn : |logisticSignValue (q.1.2 i) - Real.tanh (gaussianLogisticSignParameter offset slope coord q.1.1 i)| ≤ 2 := by
      refine (abs_sub _ _).trans ?_
      have hsign : |logisticSignValue (q.1.2 i)| = 1 := by cases q.1.2 i <;> simp [logisticSignValue]
      rw [hsign]
      linarith [Real.abs_tanh_lt_one (gaussianLogisticSignParameter offset slope coord q.1.1 i)]
    have hv : |U q.2 (coord i)| ≤ C := by
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le _ _).trans (hC q.2)
    calc
      _ ≤ 2 * (|slope i| * |U q.2 (coord i)|) := mul_le_mul_of_nonneg_right hn (by positivity)
      _ ≤ 2 * (|slope i| * C) := by gcongr
      _ = _ := by ring
  change (∫ q, F q ∂P) = ∫ q, G q ∂P
  rw [integral_finSigns_release μ S K hF hD hFb,
    integral_finSigns_release μ S K hG (integrable_const M) hGb]
  apply Finset.sum_congr rfl
  intro b _
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  have ht := stdGaussian_logisticSign_tailTransfer_scaled T (U y) offset slope coord b
  dsimp only at ht
  simpa only [S, gaussianLogisticSignKernel, logisticSignKernel, Kernel.coe_mk, F, G, z, m, mul_comm, mul_left_comm, mul_assoc] using ht


section GaussianTypes

variable {m : ℕ}

/-- Natural parameter of each observed sign in the Gaussian latent-type
model, with the sampling labels fixed. -/
def gaussianTypeSignParameter (center : ι → ℝ) (coord : ι → Fin p) (label : ι → Fin m)
    (H : Dataset (E p) m) (i : ι) : ℝ :=
  center i + H (label i) (coord i)

/-- Actual independent sign kernel given all latent Gaussian type vectors
and the fixed labels. -/
def gaussianTypeSignKernel (center : ι → ℝ) (coord : ι → Fin p) (label : ι → Fin m) :
    Kernel (Dataset (E p) m) (ι → Bool) :=
  logisticSignKernel (gaussianTypeSignParameter center coord label) (by
    apply Measurable.of_eval
    intro i
    exact measurable_const.add
      ((EuclideanSpace.proj (coord i)).continuous.measurable.comp (measurable_pi_apply (label i))))

instance (center : ι → ℝ) (coord : ι → Fin p) (label : ι → Fin m) :
    IsMarkovKernel (gaussianTypeSignKernel center coord label) := by
  unfold gaussianTypeSignKernel
  infer_instance

/-- The score contribution from the selected type, with each sign's
coordinate direction included. -/
def gaussianTypeSignScore (center : ι → ℝ) (coord : ι → Fin p) (label : ι → Fin m)
    (j : Fin m) (b : ι → Bool) (v : E p) (H : Dataset (E p) m) : ℝ :=
  ∑ i, (logisticSignValue (b i) - Real.tanh (gaussianTypeSignParameter center coord label H i)) *
    (if label i = j then v (coord i) else 0)

set_option maxHeartbeats 900000 in
/-- The Gaussian tail-transfer identity after integrating every Gaussian type
and the actual sign and output law, conditional on fixed labels and centers. -/
theorem stdGaussian_typeSign_tailTransfer_release {Y : Type*} [MeasurableSpace Y]
    (T : ℝ) (center : ι → ℝ) (coord : ι → Fin p) (label : ι → Fin m) (j : Fin m)
    (K : Kernel (ι → Bool) Y) [IsMarkovKernel K]
    (U : Y → E p) (hU : Measurable U) {C : ℝ} (hC : ∀ y, ‖U y‖ ≤ C) :
    let μ := iidLaw (stdGaussian (E p)) m
    let S := gaussianTypeSignKernel center coord label
    let P := (μ ⊗ₘ S) ⊗ₘ K.comap Prod.snd measurable_snd
    let z := fun q : (Dataset (E p) m × (ι → Bool)) × Y => ⟪U q.2, q.1.1 j⟫ / ‖U q.2‖
    (∫ q, ‖U q.2‖ * (max 0 (z q - T) - ∫ x, max 0 (x - T) ∂gaussianReal 0 1) ∂P) =
      ∫ q, standardNormalHingeStein T (z q) *
        gaussianTypeSignScore center coord label j q.1.2 (U q.2) q.1.1 ∂P := by
  classical
  dsimp only
  let γ := stdGaussian (E p)
  let μ := iidLaw γ m
  let S := gaussianTypeSignKernel center coord label
  let P := (μ ⊗ₘ S) ⊗ₘ K.comap Prod.snd measurable_snd
  let Q := (Dataset (E p) m × (ι → Bool)) × Y
  let z := fun q : Q => ⟪U q.2, q.1.1 j⟫ / ‖U q.2‖
  let cent := ∫ x, max 0 (x - T) ∂gaussianReal 0 1
  let F := fun q : Q => ‖U q.2‖ * (max 0 (z q - T) - cent)
  let G := fun q : Q => standardNormalHingeStein T (z q) *
    gaussianTypeSignScore center coord label j q.1.2 (U q.2) q.1.1
  have hU' := hU.comp (measurable_snd : Measurable (fun q : Q => q.2))
  have hH := (measurable_fst.comp measurable_fst : Measurable (fun q : Q => q.1.1))
  have hZ : Measurable z := (hU'.inner ((measurable_pi_apply j).comp hH)).div hU'.norm
  have hF : Measurable F := hU'.norm.mul ((measurable_const.max (hZ.sub measurable_const)).sub measurable_const)
  have hTanh : Measurable Real.tanh := by
    rw [show Real.tanh = fun x => Real.sinh x / Real.cosh x from funext Real.tanh_eq_sinh_div_cosh]
    fun_prop
  have hscore : Measurable (fun q : Q => gaussianTypeSignScore center coord label j q.1.2 (U q.2) q.1.1) := by
    unfold gaussianTypeSignScore
    refine Finset.measurable_fun_sum _ (fun i _ => ?_)
    have hb : Measurable (fun b : ι → Bool => logisticSignValue (b i)) :=
      (measurable_of_finite _ : Measurable logisticSignValue).comp (measurable_pi_apply i)
    have hparam : Measurable (fun q : Q => gaussianTypeSignParameter center coord label q.1.1 i) :=
      measurable_const.add ((EuclideanSpace.proj (coord i)).continuous.measurable.comp
        ((measurable_pi_apply (label i)).comp hH))
    apply ((hb.comp (measurable_snd.comp measurable_fst)).sub (hTanh.comp hparam)).mul
    by_cases hi : label i = j
    · simp only [hi, if_true]
      exact (EuclideanSpace.proj (coord i)).continuous.measurable.comp hU'
    · simp only [hi, if_false]
      exact measurable_const
  have hG : Measurable G :=
    ((continuous_standardNormalHingeStein T).measurable.comp hZ).mul hscore
  let D := fun H : Dataset (E p) m => C * (‖H j‖ + |T| + |cent|)
  have hD : Integrable D μ := by
    have hh : Integrable (fun x : E p => C * (‖x‖ + |T| + |cent|)) γ :=
      ((IsGaussian.integrable_id (μ := γ)).norm.add (integrable_const |T|) |>.add
        (integrable_const |cent|)).const_mul C
    exact (measurePreserving_eval (fun _ : Fin m => γ) j).integrable_comp_of_integrable hh
  have hFb (q : Q) : ‖F q‖ ≤ D q.1.1 := by
    have hC' : 0 ≤ C := (norm_nonneg (U q.2)).trans (hC q.2)
    have hzabs : |z q| ≤ ‖q.1.1 j‖ := by
      by_cases h : ‖U q.2‖ = 0
      · simp [z, h]
      · unfold z
        rw [abs_div, abs_of_nonneg (norm_nonneg (U q.2))]
        exact (div_le_iff₀ (lt_of_le_of_ne (norm_nonneg (U q.2)) (Ne.symm h))).2
          (by simpa only [mul_comm] using abs_real_inner_le_norm (U q.2) (q.1.1 j))
    unfold F D
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg (U q.2)), Real.norm_eq_abs]
    have hb : |max 0 (z q - T) - cent| ≤ ‖q.1.1 j‖ + |T| + |cent| := by
      refine (abs_sub _ _).trans (add_le_add_left ?_ _)
      rw [abs_of_nonneg (le_max_left _ _)]
      exact max_le (by positivity) ((le_abs_self _).trans ((abs_sub _ _).trans (add_le_add_left hzabs _)))
    exact mul_le_mul (hC q.2) hb (abs_nonneg _) hC'
  let D' := fun _ : Dataset (E p) m => ∑ _ : ι, 2 * C
  have hD' : Integrable D' μ := integrable_const _
  have hGb (q : Q) : ‖G q‖ ≤ D' q.1.1 := by
    unfold G
    rw [norm_mul, Real.norm_of_nonneg (standardNormalHingeStein_bounds T _).1, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_right (standardNormalHingeStein_bounds T _).2 (abs_nonneg _)).trans ?_
    rw [one_mul]
    unfold gaussianTypeSignScore D'
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    have hn : |logisticSignValue (q.1.2 i) - Real.tanh (gaussianTypeSignParameter center coord label q.1.1 i)| ≤ 2 := by
      refine (abs_sub _ _).trans ?_
      have hsign : |logisticSignValue (q.1.2 i)| = 1 := by cases q.1.2 i <;> simp [logisticSignValue]
      rw [hsign]
      linarith [Real.abs_tanh_lt_one (gaussianTypeSignParameter center coord label q.1.1 i)]
    have hv : |if label i = j then U q.2 (coord i) else (0 : ℝ)| ≤ C := by
      by_cases h : label i = j
      · rw [ite_eq_left h, ← Real.norm_eq_abs]
        exact (PiLp.norm_apply_le _ _).trans (hC q.2)
      · rw [ite_eq_right h, abs_zero]
        exact (norm_nonneg (U q.2)).trans (hC q.2)
    exact mul_le_mul hn hv (abs_nonneg _) (by norm_num)
  change (∫ q, F q ∂P) = ∫ q, G q ∂P
  rw [integral_finSigns_release μ S K hF hD hFb, integral_finSigns_release μ S K hG hD' hGb]
  apply Finset.sum_congr rfl
  intro b _
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  let h := fun w : Dataset (E p) m × E p => Function.update w.1 j w.2
  have hh : Measurable h := by
    apply Measurable.of_eval
    intro k
    by_cases hk : k = j
    · subst k
      simpa only [h, Function.update_self] using (measurable_snd : Measurable (fun w : Dataset (E p) m × E p => w.2))
    · have hcoord : Measurable (fun w : Dataset (E p) m × E p => w.1 k) :=
        (measurable_pi_apply k).comp measurable_fst
      simpa only [h, Function.update_of_ne hk] using hcoord
  have hmap : (μ.prod γ).map h = μ := by
    have hν : Function.update (fun _ : Fin m => γ) j γ = fun _ => γ := by
      funext k
      by_cases hk : k = j <;> simp [Function.update, hk]
    simpa only [μ, iidLaw, hν] using pi_update_replace (fun _ : Fin m => γ) γ j
  let W₁ := fun H : Dataset (E p) m => (S H).real {b} * F ((H,b),y)
  let W₂ := fun H : Dataset (E p) m => (S H).real {b} * G ((H,b),y)
  have hmass : Measurable (fun H : Dataset (E p) m => (S H).real {b}) :=
    (S.measurable_coe (measurableSet_singleton b)).ennreal_toReal
  have hpair : Measurable (fun H : Dataset (E p) m => ((H,b),y)) :=
    (measurable_id.prodMk measurable_const).prodMk measurable_const
  have hW₁ : Measurable W₁ := hmass.mul (hF.comp hpair)
  have hW₂ : Measurable W₂ := hmass.mul (hG.comp hpair)
  have hW₁i : Integrable W₁ μ := by
    refine hD.mono' hW₁.aestronglyMeasurable (Eventually.of_forall fun H => ?_)
    unfold W₁
    rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ (S H).real {b} from ENNReal.toReal_nonneg)]
    exact (mul_le_of_le_one_left (norm_nonneg _) measureReal_le_one).trans (hFb ((H,b),y))
  have hW₂i : Integrable W₂ μ := by
    refine hD'.mono' hW₂.aestronglyMeasurable (Eventually.of_forall fun H => ?_)
    unfold W₂
    rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ (S H).real {b} from ENNReal.toReal_nonneg)]
    exact (mul_le_of_le_one_left (norm_nonneg _) measureReal_le_one).trans (hGb ((H,b),y))
  let mp : MeasurePreserving h (μ.prod γ) μ := ⟨hh, hmap⟩
  change (∫ H, W₁ H ∂μ) = ∫ H, W₂ H ∂μ
  have h1 : (∫ H, W₁ H ∂μ) = ∫ w, W₁ (h w) ∂μ.prod γ := by
    calc
      _ = ∫ H, W₁ H ∂((μ.prod γ).map h) := by rw [hmap]
      _ = _ := integral_map hh.aemeasurable hW₁.aestronglyMeasurable
  have h2 : (∫ H, W₂ H ∂μ) = ∫ w, W₂ (h w) ∂μ.prod γ := by
    calc
      _ = ∫ H, W₂ H ∂((μ.prod γ).map h) := by rw [hmap]
      _ = _ := integral_map hh.aemeasurable hW₂.aestronglyMeasurable
  have hfub1 := integral_prod (fun w => W₁ (h w)) (mp.integrable_comp_of_integrable hW₁i)
  have hfub2 := integral_prod (fun w => W₂ (h w)) (mp.integrable_comp_of_integrable hW₂i)
  rw [h1, h2, hfub1, hfub2]
  apply integral_congr_ae
  refine Eventually.of_forall fun H => ?_
  let offset := fun i => center i + if label i = j then 0 else H (label i) (coord i)
  let slope := fun i : ι => if label i = j then (1 : ℝ) else 0
  have hparam (x : E p) : gaussianTypeSignParameter center coord label (h (H,x)) =
      gaussianLogisticSignParameter offset slope coord x := by
    funext i
    by_cases hi : label i = j
    · simp [gaussianTypeSignParameter, gaussianLogisticSignParameter, h, offset, slope, hi]
    · simp [gaussianTypeSignParameter, gaussianLogisticSignParameter, h, offset, slope, hi, Function.update_of_ne]
  have hmassEq (x : E p) : (S (h (H,x))).real {b} =
      (logisticSignProductLaw (gaussianLogisticSignParameter offset slope coord x)).real {b} := by
    change (logisticSignProductLaw (gaussianTypeSignParameter center coord label (h (H,x)))).real {b} = _
    rw [hparam]
  have hscoreEq (x : E p) : gaussianTypeSignScore center coord label j b (U y) (h (H,x)) =
      gaussianLogisticSignScore offset slope coord b (U y) x := by
    unfold gaussianTypeSignScore gaussianLogisticSignScore
    rw [hparam]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : label i = j <;> simp [slope, hi]
  have he (x : E p) : (h (H,x)) j = x := by simp [h]
  simp only [W₁, W₂, F, G, z, hmassEq, hscoreEq, he]
  have ht := stdGaussian_logisticSign_tailTransfer_scaled T (U y) offset slope coord b
  simpa only [cent, mul_comm, mul_left_comm, mul_assoc] using ht

end GaussianTypes


section GaussianTypeFamily

variable {m : ℕ}

/-- With random centers or labels supplied as public conditioning variables,
the full latent type, sign and randomized output kernel. -/
def gaussianTypeSignFamily {B Y : Type*} [MeasurableSpace B] [MeasurableSpace Y]
    (center : B → ι → ℝ) (coord : ι → Fin p) (label : B → ι → Fin m)
    (hparam : Measurable (fun q : B × Dataset (E p) m =>
      gaussianTypeSignParameter (center q.1) coord (label q.1) q.2))
    (K : Kernel (ι → Bool) Y) :
    Kernel B ((Dataset (E p) m × (ι → Bool)) × Y) :=
  (Kernel.const B (iidLaw (stdGaussian (E p)) m) ⊗ₖ
    logisticSignKernel (fun q : B × Dataset (E p) m =>
      gaussianTypeSignParameter (center q.1) coord (label q.1) q.2) hparam) ⊗ₖ
    K.comap (fun q : B × (Dataset (E p) m × (ι → Bool)) => q.2.2)
      (measurable_snd.comp measurable_snd)

instance {B Y : Type*} [MeasurableSpace B] [MeasurableSpace Y]
    (center : B → ι → ℝ) (coord : ι → Fin p) (label : B → ι → Fin m)
    (hparam : Measurable (fun q : B × Dataset (E p) m =>
      gaussianTypeSignParameter (center q.1) coord (label q.1) q.2))
    (K : Kernel (ι → Bool) Y) [IsMarkovKernel K] :
    IsMarkovKernel (gaussianTypeSignFamily center coord label hparam K) := by
  unfold gaussianTypeSignFamily
  infer_instance

/-- The random-parameter family has exactly the fixed-center and fixed-label
conditional law already used in Gaussian type-score transfer. -/
theorem gaussianTypeSignFamily_apply {B Y : Type*} [MeasurableSpace B] [MeasurableSpace Y]
    (center : B → ι → ℝ) (coord : ι → Fin p) (label : B → ι → Fin m)
    (hparam : Measurable (fun q : B × Dataset (E p) m =>
      gaussianTypeSignParameter (center q.1) coord (label q.1) q.2))
    (K : Kernel (ι → Bool) Y) [IsMarkovKernel K] (b : B) :
    gaussianTypeSignFamily center coord label hparam K b =
      ((iidLaw (stdGaussian (E p)) m) ⊗ₘ gaussianTypeSignKernel (center b) coord (label b))
        ⊗ₘ K.comap Prod.snd measurable_snd := by
  unfold gaussianTypeSignFamily
  rw [Kernel.compProd_apply_eq_compProd_sectR, Kernel.compProd_apply_eq_compProd_sectR,
    Kernel.const_apply]
  rfl

set_option maxHeartbeats 850000 in
/-- Integrates the type's tail-transfer identity over arbitrary random
conditioning variables supplying the centers, sampling labels and the score
direction. The selected type is sampled independently of those variables. -/
theorem gaussianTypeSignFamily_tailTransfer {B Y : Type*} [MeasurableSpace B] [MeasurableSpace Y]
    (ν : Measure B) [IsProbabilityMeasure ν] (T : ℝ)
    (center : B → ι → ℝ) (coord : ι → Fin p) (label : B → ι → Fin m) (j : Fin m)
    (hlabel : Measurable label)
    (hparam : Measurable (fun q : B × Dataset (E p) m =>
      gaussianTypeSignParameter (center q.1) coord (label q.1) q.2))
    (K : Kernel (ι → Bool) Y) [IsMarkovKernel K] (U : B × Y → E p)
    (hU : Measurable U) {C : ℝ} (hC : ∀ q, ‖U q‖ ≤ C) :
    let P := ν ⊗ₘ gaussianTypeSignFamily center coord label hparam K
    let v := fun q : B × ((Dataset (E p) m × (ι → Bool)) × Y) => U (q.1,q.2.2)
    let z := fun q : B × ((Dataset (E p) m × (ι → Bool)) × Y) =>
      ⟪v q, q.2.1.1 j⟫ / ‖v q‖
    (∫ q, ‖v q‖ * (max 0 (z q - T) - ∫ x, max 0 (x - T) ∂gaussianReal 0 1) ∂P) =
      ∫ q, standardNormalHingeStein T (z q) *
        gaussianTypeSignScore (center q.1) coord (label q.1) j q.2.1.2 (v q) q.2.1.1 ∂P := by
  classical
  dsimp only
  let μ := iidLaw (stdGaussian (E p)) m
  let R := gaussianTypeSignFamily center coord label hparam K
  let P := ν ⊗ₘ R
  let Q := B × ((Dataset (E p) m × (ι → Bool)) × Y)
  let H := fun q : Q => q.2.1.1
  let v := fun q : Q => U (q.1,q.2.2)
  let z := fun q : Q => ⟪v q, H q j⟫ / ‖v q‖
  let c := ∫ x, max 0 (x - T) ∂gaussianReal 0 1
  let F := fun q : Q => ‖v q‖ * (max 0 (z q - T) - c)
  let G := fun q : Q => standardNormalHingeStein T (z q) *
    gaussianTypeSignScore (center q.1) coord (label q.1) j q.2.1.2 (v q) (H q)
  have hH : Measurable H := measurable_fst.comp (measurable_fst.comp measurable_snd)
  have hv : Measurable v := hU.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hz : Measurable z := (hv.inner ((measurable_pi_apply j).comp hH)).div hv.norm
  have hF : Measurable F := hv.norm.mul ((measurable_const.max (hz.sub measurable_const)).sub measurable_const)
  have hTanh : Measurable Real.tanh := by
    rw [show Real.tanh = fun x => Real.sinh x / Real.cosh x from funext Real.tanh_eq_sinh_div_cosh]
    fun_prop
  have hscore : Measurable (fun q : Q =>
      gaussianTypeSignScore (center q.1) coord (label q.1) j q.2.1.2 (v q) (H q)) := by
    unfold gaussianTypeSignScore
    refine Finset.measurable_fun_sum _ (fun i _ => ?_)
    have hb : Measurable (fun b : ι → Bool => logisticSignValue (b i)) :=
      (measurable_of_finite _ : Measurable logisticSignValue).comp (measurable_pi_apply i)
    have hc : Measurable (fun q : Q => gaussianTypeSignParameter (center q.1) coord (label q.1) (H q) i) :=
      (measurable_pi_apply i).comp (hparam.comp (measurable_fst.prodMk hH))
    apply ((hb.comp (measurable_snd.comp (measurable_fst.comp measurable_snd))).sub (hTanh.comp hc)).mul
    refine Measurable.ite (((measurable_pi_apply i).comp (hlabel.comp measurable_fst)) (measurableSet_singleton j))
      ((EuclideanSpace.proj (coord i)).continuous.measurable.comp hv) measurable_const
  have hG : Measurable G :=
    ((continuous_standardNormalHingeStein T).measurable.comp hz).mul hscore
  have hHlaw : MeasurePreserving H P μ := by
    refine ⟨hH, ?_⟩
    ext A hA
    rw [Measure.map_apply hH hA, Measure.compProd_apply (hA.preimage hH)]
    have hs (b : B) : (R b) ((fun w : (Dataset (E p) m × (ι → Bool)) × Y => w.1.1) ⁻¹' A) = μ A := by
      rw [gaussianTypeSignFamily_apply center coord label hparam K b]
      let Rb := (μ ⊗ₘ gaussianTypeSignKernel (center b) coord (label b)) ⊗ₘ K.comap Prod.snd measurable_snd
      change Rb ((Prod.fst ∘ Prod.fst) ⁻¹' A) = μ A
      rw [← Measure.map_apply (measurable_fst.comp measurable_fst) hA,
        ← Measure.map_map measurable_fst measurable_fst]
      change Rb.fst.fst A = μ A
      simp [Rb, Measure.fst_compProd]
    change (∫⁻ b, (R b) ((fun w : (Dataset (E p) m × (ι → Bool)) × Y => w.1.1) ⁻¹' A) ∂ν) = μ A
    simp [hs]
  let D := fun h : Dataset (E p) m => C * (‖h j‖ + |T| + |c|)
  have hD : Integrable D μ := by
    have hh : Integrable (fun x : E p => C * (‖x‖ + |T| + |c|)) (stdGaussian (E p)) :=
      ((IsGaussian.integrable_id (μ := stdGaussian (E p))).norm.add (integrable_const |T|) |>.add
        (integrable_const |c|)).const_mul C
    exact (measurePreserving_eval (fun _ : Fin m => stdGaussian (E p)) j).integrable_comp_of_integrable hh
  have hFi : Integrable F P := by
    refine (hHlaw.integrable_comp_of_integrable hD).mono' hF.aestronglyMeasurable
      (Eventually.of_forall fun q => ?_)
    have hCq : ‖v q‖ ≤ C := hC _
    have hC' : 0 ≤ C := (norm_nonneg (v q)).trans hCq
    have hzabs : |z q| ≤ ‖H q j‖ := by
      by_cases h : ‖v q‖ = 0
      · simp [z, h]
      · unfold z
        rw [abs_div, abs_of_nonneg (norm_nonneg (v q))]
        exact (div_le_iff₀ (lt_of_le_of_ne (norm_nonneg (v q)) (Ne.symm h))).2
          (by simpa only [mul_comm] using abs_real_inner_le_norm (v q) (H q j))
    change ‖F q‖ ≤ D (H q)
    unfold F D
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg (v q)), Real.norm_eq_abs]
    have hb : |max 0 (z q - T) - c| ≤ ‖H q j‖ + |T| + |c| := by
      refine (abs_sub _ _).trans (add_le_add_left ?_ _)
      rw [abs_of_nonneg (le_max_left _ _)]
      exact max_le (by positivity) ((le_abs_self _).trans ((abs_sub _ _).trans (add_le_add_left hzabs _)))
    exact mul_le_mul hCq hb (abs_nonneg _) hC'
  have hGi : Integrable G P := by
    let D' := ∑ _ : ι, 2 * C
    refine (integrable_const D').mono' hG.aestronglyMeasurable (Eventually.of_forall fun q => ?_)
    unfold G
    rw [norm_mul, Real.norm_of_nonneg (standardNormalHingeStein_bounds T _).1, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_right (standardNormalHingeStein_bounds T _).2 (abs_nonneg _)).trans ?_
    rw [one_mul]
    unfold D' gaussianTypeSignScore
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    have hn : |logisticSignValue (q.2.1.2 i) - Real.tanh
        (gaussianTypeSignParameter (center q.1) coord (label q.1) (H q) i)| ≤ 2 := by
      refine (abs_sub _ _).trans ?_
      have hsign : |logisticSignValue (q.2.1.2 i)| = 1 := by cases q.2.1.2 i <;> simp [logisticSignValue]
      rw [hsign]
      linarith [Real.abs_tanh_lt_one (gaussianTypeSignParameter (center q.1) coord (label q.1) (H q) i)]
    have hvb : |if label q.1 i = j then v q (coord i) else (0 : ℝ)| ≤ C := by
      by_cases h : label q.1 i = j
      · rw [ite_eq_left h, ← Real.norm_eq_abs]
        exact (PiLp.norm_apply_le _ _).trans (hC _)
      · rw [ite_eq_right h, abs_zero]
        exact (norm_nonneg (v q)).trans (hC _)
    exact mul_le_mul hn hvb (abs_nonneg _) (by norm_num)
  change (∫ q, F q ∂P) = ∫ q, G q ∂P
  rw [Measure.integral_compProd hFi, Measure.integral_compProd hGi]
  apply integral_congr_ae
  refine Eventually.of_forall fun b => ?_
  have hb : Measurable (fun y => U (b,y)) := hU.comp (measurable_const.prodMk measurable_id)
  have hcond := stdGaussian_typeSign_tailTransfer_release T (center b) coord (label b) j K
    (fun y => U (b,y)) hb (fun y => hC (b,y))
  dsimp only at hcond
  simp only [R, gaussianTypeSignFamily_apply center coord label hparam K b,
    F, G, z, H, v, c]
  exact hcond

end GaussianTypeFamily

/-- Conditional on all other natural parameters and the row labels, the
common scalar location of this Gaussian type column has its actual
Gaussian shared-score pairing for any bounded kernel readout. -/
theorem uniformHalfLaw_gaussianLogisticSign_sharedScore_release
    {ι Y : Type*} [Fintype ι] [MeasurableSpace Y] {p : ℕ}
    (offset slope : ι → ℝ) (label : ι → Fin p)
    (K : Kernel (ι → Bool) Y) [IsMarkovKernel K]
    (a : Y → ℝ) (ha : Measurable a) {C : ℝ} (hC : ∀ y, ‖a y‖ ≤ C)
    (b : ℝ → ℝ) :
    let u : E p := WithLp.toLp 2 (fun _ => (1 : ℝ))
    let R := K ∘ₖ gaussianLogisticSignKernel offset slope label
    (∫ t : ℝ, (1 / 4 - t ^ 2) *
      (∫ z : E p, ((∫ y, a y ∂R (t • u + z)) - b t) *
        (∑ j : Fin p, z j) ∂stdGaussian (E p)) ∂uniformHalfLaw) =
      2 * ∫ t : ℝ, t *
        (∫ z : E p, (∫ y, a y ∂R (t • u + z)) ∂stdGaussian (E p)) ∂uniformHalfLaw := by
  dsimp only
  let R := K ∘ₖ gaussianLogisticSignKernel offset slope label
  let f (z : E p) := ∫ y, a y ∂R z
  have hf : Measurable f := (ha.stronglyMeasurable.integral_kernel (κ := R)).measurable
  have hbound (z : E p) : ‖f z‖ ≤ C := by
    change ‖∫ y, a y ∂R z‖ ≤ C
    simpa only [probReal_univ, mul_one] using
      (norm_integral_le_of_norm_le_const (μ := R z) (Filter.Eventually.of_forall hC))
  simpa only [zero_add] using
    uniformHalfLaw_gaussianSharedShift_centered_score_identity (0 : E p) f hf hbound b

end FormalDP
