import FormalDP.Papers.FiniteSample.VectorSubsamplePure
import FormalDP.Privacy.Gaussian
import FormalDP.Statistics.Models.BernoulliSample
import FormalDP.Probability.Counts
import Mathlib.InformationTheory.Hamming
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! Lower bound for public subsampling followed by pure DP. The proof compares the
likelihood second moment of the public sample to the lower tail of the
number of wrongly recovered signs under a fair independent reference. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators RealInnerProductSpace

namespace FormalDP

private def secondOrder : RenyiOrder := ⟨2, by norm_num⟩

private theorem sq_event_le_secondMoment {Y : Type*} [MeasurableSpace Y]
    (P Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hac : P ≪ Q)
    {A : Set Y} (hA : MeasurableSet A) :
    P A ^ 2 ≤ renyiMoment secondOrder P Q * Q A := by
  let g : Y → ℝ≥0∞ := A.indicator fun _ => 1
  have hg : Measurable g := measurable_const.indicator hA
  have hpow : (∫⁻ y, g y ^ (2 : ℝ) ∂Q) = Q A := by
    have heq (y : Y) : g y ^ (2 : ℝ) = g y := by
      by_cases hy : y ∈ A <;> simp [g, hy]
    simp_rw [heq]
    rw [show g = A.indicator (fun _ => (1 : ℝ≥0∞)) from rfl, lintegral_indicator hA,
      lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, one_mul]
  have hm := ENNReal.lintegral_mul_le_Lp_mul_Lq Q Real.HolderConjugate.two_two
    (Measure.measurable_rnDeriv P Q).aemeasurable hg.aemeasurable
  have hfirst : (∫⁻ y, ((P.rnDeriv Q) * g) y ∂Q) = P A := by
    calc
      _ = ∫⁻ y, A.indicator (P.rnDeriv Q) y ∂Q := by
        apply lintegral_congr
        intro y
        by_cases hy : y ∈ A <;> simp [g, hy]
      _ = _ := by
        rw [lintegral_indicator hA, ← withDensity_apply _ hA,
          Measure.withDensity_rnDeriv_eq P Q hac]
  rw [renyiMoment_of_ac _ _ _ hac]
  change P A ^ 2 ≤ (∫⁻ y, (P.rnDeriv Q y) ^ (2 : ℝ) ∂Q) * Q A
  rw [hfirst, hpow] at hm
  have hs := pow_le_pow_left' hm 2
  have hone (x : ℝ≥0∞) : (x ^ (1 / (2 : ℝ))) ^ (2 : ℕ) = x := by
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  simpa only [mul_pow, hone] using hs

private def fairSign : Measure Bool := bernoulliSignLaw 0 (by norm_num)

private instance : IsProbabilityMeasure fairSign := by unfold fairSign; infer_instance

private theorem fairSign_singleton (b : Bool) : fairSign {b} = ENNReal.ofReal (1 / 2) := by
  unfold fairSign bernoulliSignLaw
  cases b
  · rw [bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton _) (by simp) (by simp)]
    norm_num [bernoulliSignParameter, unitInterval.coe_toNNReal, ← ENNReal.ofReal_coe_nnreal]
  · rw [bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton _) (by simp) (by simp)]
    norm_num [bernoulliSignParameter, unitInterval.coe_toNNReal, ← ENNReal.ofReal_coe_nnreal]

private theorem sign_secondMoment (t : ℝ) (ht : |t| ≤ 1) :
    renyiMoment secondOrder (bernoulliSignLaw t ht) fairSign = ENNReal.ofReal (1 + t ^ 2) := by
  let f : Bool → ℝ≥0∞ := fun b => ENNReal.ofReal (if b then 1 + t else 1 - t)
  have hf : Measurable f := measurable_of_finite _
  have hfn (b : Bool) : 0 ≤ (if b then 1 + t else 1 - t) := by
    rcases abs_le.mp ht with ⟨htl, htr⟩
    cases b <;> simp <;> linarith
  have he : fairSign.withDensity f = bernoulliSignLaw t ht := by
    apply Measure.ext_of_singleton
    intro b
    rw [withDensity_apply _ (measurableSet_singleton b), Measure.restrict_singleton,
      lintegral_smul_measure, lintegral_dirac, fairSign_singleton, smul_eq_mul,
      ← ENNReal.ofReal_mul (by norm_num)]
    unfold bernoulliSignLaw
    cases b
    · rw [bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton _) (by simp) (by simp)]
      simp only [unitInterval.coe_toNNReal, ← ENNReal.ofReal_coe_nnreal]
      change ENNReal.ofReal (1 / 2 * (1 - t)) = ENNReal.ofReal (1 - (1 + t) / 2)
      congr 1
      ring
    · rw [bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton _) (by simp) (by simp)]
      simp only [unitInterval.coe_toNNReal, ← ENNReal.ofReal_coe_nnreal]
      change ENNReal.ofReal (1 / 2 * (1 + t)) = ENNReal.ofReal ((1 + t) / 2)
      congr 1
      ring
  rw [← he, renyiMoment_of_ac _ _ _ (withDensity_absolutelyContinuous _ _)]
  calc
    _ = ∫⁻ b, f b ^ (2 : ℕ) ∂fairSign := by
      apply lintegral_congr_ae
      filter_upwards [Measure.rnDeriv_withDensity fairSign hf] with b hb
      rw [hb]
      exact ENNReal.rpow_two _
    _ = _ := by
      rw [lintegral_fintype, Fintype.sum_bool]
      have hp : 0 ≤ 1 + t := hfn true
      have hm : 0 ≤ 1 - t := hfn false
      simp only [fairSign_singleton, f, if_true, Bool.false_eq_true, if_false]
      rw [← ENNReal.ofReal_pow hp, ← ENNReal.ofReal_pow hm,
        ← ENNReal.ofReal_mul (sq_nonneg (1 + t)), ← ENNReal.ofReal_mul (sq_nonneg (1 - t))]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

private theorem fairSign_xor_map (b : Bool) :
    fairSign.map (fun a => a.xor b) = fairSign := by
  apply Measure.ext_of_singleton
  intro a
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _)]
  have h : (fun y => y.xor b) ⁻¹' {a} = {a.xor b} := by
    ext y
    cases a <;> cases b <;> cases y <;> simp
  rw [h, fairSign_singleton, fairSign_singleton]

private theorem fairSign_hamming_tail {d : ℕ} (hd : 0 < d) (w : VectorSignRecord d) :
    iidLaw fairSign d {v : VectorSignRecord d | (hammingDist v w : ℝ) < (d : ℝ) / 8} ≤
      ENNReal.ofReal (Real.exp (-(9 * (d : ℝ)) / 32)) := by
  let D := {v : VectorSignRecord d | (hammingDist v (fun _ => false) : ℝ) < (d : ℝ) / 8}
  let f : VectorSignRecord d → VectorSignRecord d := fun v i => (v i).xor (w i)
  have he (v : VectorSignRecord d) : hammingDist (f v) (fun _ => false) = hammingDist v w := by
    unfold hammingDist
    congr 1
    apply Finset.filter_congr
    intro j _
    dsimp [f]
    cases v j <;> cases w j <;> decide
  have hm : (iidLaw fairSign d).map f = iidLaw fairSign d := by
    change (Measure.pi (fun _ : Fin d => fairSign)).map f = _
    let g (i : Fin d) (b : Bool) := b.xor (w i)
    letI (i : Fin d) : IsProbabilityMeasure (fairSign.map (g i)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_of_finite (g i)).aemeasurable).mpr inferInstance
    have hg := Measure.pi_map_pi (μ := fun _ : Fin d => fairSign) (f := g)
      (fun i => (measurable_of_finite (g i)).aemeasurable)
    rw [show f = fun v i => g i (v i) from rfl, hg]
    simp only [g, fairSign_xor_map, iidLaw]
  rw [show {v : VectorSignRecord d | (hammingDist v w : ℝ) < (d : ℝ) / 8} = f ⁻¹' D by
        ext v; simp [D, he],
    ← Measure.map_apply (measurable_of_finite f) (Set.toFinite D).measurableSet, hm]
  have hco : (0 : ℝ) < d := by exact_mod_cast hd
  let C := {c : DatasetCountProfile Bool d | (3 * (d : ℝ)) / 8 ≤ -((c.val true : ℝ) - (d : ℝ) / 2)}
  have hsubset : D ⊆ datasetCountProfile ⁻¹' C := by
    intro v hv
    have hv' : hammingDist v (fun _ => false) = datasetCounts v true := by
      simp [hammingDist, datasetCounts, Fintype.card_subtype, Bool.not_eq_false]
    have hv'' : (hammingDist v (fun _ => false) : ℝ) < (d : ℝ) / 8 := hv
    rw [hv'] at hv''
    change (3 * (d : ℝ)) / 8 ≤ -((datasetCounts v true : ℝ) - (d : ℝ) / 2)
    linarith
  apply (measure_mono hsubset).trans
  rw [← Measure.map_apply (measurable_of_finite datasetCountProfile) (Set.toFinite C).measurableSet]
  change iidCountLaw fairSign d C ≤ _
  have hp : fairSign.real {true} = 1 / 2 := by
    rw [measureReal_def, fairSign_singleton, ENNReal.toReal_ofReal (by norm_num)]
  have hs : HasSubgaussianMGF
      (fun c : DatasetCountProfile Bool d => (c.val true : ℝ) - (d : ℝ) / 2)
      ((d : ℝ≥0) / 4) (iidCountLaw fairSign d) := by
    simpa [hp, div_eq_mul_inv] using iidCountLaw_subgaussian fairSign d true
  have ht := hs.neg.measure_ge_le (show 0 ≤ (3 * (d : ℝ)) / 8 by positivity)
  have hexp : -((3 * (d : ℝ)) / 8) ^ 2 / (2 * ((d : ℝ≥0) / 4 : ℝ≥0)) =
      -(9 * (d : ℝ)) / 32 := by
    push_cast
    field_simp
    ring
  rw [hexp] at ht
  change (iidCountLaw fairSign d).real C ≤ _ at ht
  simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using ENNReal.ofReal_le_ofReal ht

private def guessSigns {d : ℕ} (z : E d) : VectorSignRecord d := fun i => if 0 ≤ z i then true else false

private theorem guessSigns_measurable (d : ℕ) : Measurable (guessSigns (d := d)) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.ite
  · exact measurableSet_le measurable_const (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).measurable
  · exact measurable_const
  · exact measurable_const

private def accurateSigns {d : ℕ} (v : VectorSignRecord d) : Set (E d) :=
  {z | (hammingDist v (guessSigns z) : ℝ) < (d : ℝ) / 8}

private theorem accurateSigns_measurable {d : ℕ} (v : VectorSignRecord d) :
    MeasurableSet (accurateSigns v) :=
  (Set.toFinite {w : VectorSignRecord d | (hammingDist v w : ℝ) < (d : ℝ) / 8}).measurableSet.preimage
    (guessSigns_measurable d)

set_option maxHeartbeats 1200000 in
private theorem exists_small_accurateSigns_reference {d : ℕ} (hd : 0 < d)
    (Q : Measure (E d)) [IsProbabilityMeasure Q] :
    ∃ v : VectorSignRecord d, Q (accurateSigns v) ≤ ENNReal.ofReal (Real.exp (-(9 * (d : ℝ)) / 32)) := by
  let μ := iidLaw fairSign d
  let a := ENNReal.ofReal (Real.exp (-(9 * (d : ℝ)) / 32))
  have hA : MeasurableSet {z : (VectorSignRecord d) × (E d) | z.2 ∈ accurateSigns z.1} := by
    change MeasurableSet ((fun z : VectorSignRecord d × E d => (z.1, guessSigns z.2)) ⁻¹'
      {z : VectorSignRecord d × VectorSignRecord d | (hammingDist z.1 z.2 : ℝ) < (d : ℝ) / 8})
    exact (Set.toFinite _).measurableSet.preimage
      (measurable_fst.prodMk ((guessSigns_measurable d).comp measurable_snd))
  have ht (z : E d) : μ {v | z ∈ accurateSigns v} ≤ a := fairSign_hamming_tail hd (guessSigns z)
  let g (x : (VectorSignRecord d) × (E d)) :=
    {z : (VectorSignRecord d) × (E d) | z.2 ∈ accurateSigns z.1}.indicator (fun _ => (1 : ℝ≥0∞)) x
  have hg : Measurable g := measurable_const.indicator hA
  have hleft (v : VectorSignRecord d) : (∫⁻ z, g (v, z) ∂Q) = Q (accurateSigns v) := by
    have h (z : E d) : g (v, z) = (accurateSigns v).indicator (fun _ => (1 : ℝ≥0∞)) z := rfl
    simp_rw [h]
    rw [lintegral_indicator (accurateSigns_measurable v), lintegral_const,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, one_mul]
  have hright (z : E d) : (∫⁻ v, g (v, z) ∂μ) = μ {v | z ∈ accurateSigns v} := by
    have h (v : VectorSignRecord d) : g (v, z) =
        {v | z ∈ accurateSigns v}.indicator (fun _ => (1 : ℝ≥0∞)) v := rfl
    simp_rw [h]
    rw [lintegral_indicator (Set.toFinite _).measurableSet, lintegral_const,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, one_mul]
  have hav : (∫⁻ v, Q (accurateSigns v) ∂μ) ≤ a := by
    simp_rw [← hleft]
    rw [lintegral_lintegral_swap hg.aemeasurable]
    simp_rw [hright]
    exact (lintegral_mono ht).trans_eq (by simp)
  let m : ℝ≥0∞ := Finset.univ.inf' Finset.univ_nonempty (fun v => Q (accurateSigns v))
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun v : VectorSignRecord d => Q (accurateSigns v))
  have hm : m ≤ ∫⁻ v, Q (accurateSigns v) ∂μ := by
    rw [← show (∫⁻ _ : VectorSignRecord d, m ∂μ) = m by simp [μ]]
    apply lintegral_mono
    intro w
    exact Finset.inf'_le _ (Finset.mem_univ w)
  exact ⟨v, hv.symm ▸ hm.trans hav⟩

private def subsampleSignal (k : ℕ) : ℝ := 1 / (4 * Real.sqrt (1 + (k : ℝ)))

private theorem subsampleSignal_pos (k : ℕ) : 0 < subsampleSignal k := by
  unfold subsampleSignal
  positivity

private theorem subsampleSignal_sq (k : ℕ) :
    subsampleSignal k ^ 2 = 1 / (16 * (1 + (k : ℝ))) := by
  rw [subsampleSignal, div_pow, mul_pow, Real.sq_sqrt (by positivity)]
  norm_num

private theorem abs_subsampleSignParameter {d : ℕ} (v : VectorSignRecord d) (k : ℕ) (j : Fin d) :
    |subsampleSignal k * vectorSignRecordValue v j| ≤ 1 := by
  rw [abs_mul, vectorSignRecordValue_abs, mul_one, abs_of_pos (subsampleSignal_pos k)]
  apply (sq_le_sq₀ (subsampleSignal_pos k).le zero_le_one).1
  rw [subsampleSignal_sq]
  apply (div_le_iff₀ (by positivity)).2
  nlinarith [show (0 : ℝ) ≤ k by positivity]

private def subsampleBiasedLaw {d : ℕ} (k : ℕ) (v : VectorSignRecord d) :
    Measure (VectorSignRecord d) :=
  Measure.pi fun j =>
    bernoulliSignLaw (subsampleSignal k * vectorSignRecordValue v j)
      (abs_subsampleSignParameter v k j)

private instance {d : ℕ} (k : ℕ) (v : VectorSignRecord d) :
    IsProbabilityMeasure (subsampleBiasedLaw k v) := by
  unfold subsampleBiasedLaw
  infer_instance

private theorem subsampleBiasedLaw_public_moment {d : ℕ} (k : ℕ) (v : VectorSignRecord d) :
    renyiMoment secondOrder (iidLaw (subsampleBiasedLaw k v) k)
      (iidLaw (iidLaw fairSign d) k) ≤ ENNReal.ofReal (Real.exp ((d : ℝ) / 16)) := by
  have hcoord (j : Fin d) :
      (subsampleSignal k * vectorSignRecordValue v j) ^ 2 = subsampleSignal k ^ 2 := by
    rw [mul_pow, ← sq_abs (vectorSignRecordValue v j), vectorSignRecordValue_abs, one_pow, mul_one]
  have hprod :
      renyiMoment secondOrder (subsampleBiasedLaw k v) (iidLaw fairSign d) =
        ENNReal.ofReal (1 + subsampleSignal k ^ 2) ^ d := by
    unfold subsampleBiasedLaw iidLaw
    rw [renyiMoment_pi]
    simp_rw [sign_secondMoment, hcoord]
    simp
  unfold iidLaw
  rw [renyiMoment_pi]
  simp_rw [show Measure.pi (fun _ : Fin d => fairSign) = iidLaw fairSign d from rfl, hprod]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
  have hstep : 1 + subsampleSignal k ^ 2 ≤ Real.exp (subsampleSignal k ^ 2) := by
    linarith [Real.add_one_le_exp (subsampleSignal k ^ 2)]
  apply (pow_le_pow_left' (ENNReal.ofReal_le_ofReal hstep) (d * k)).trans
  rw [← ENNReal.ofReal_pow (Real.exp_nonneg _), ← Real.exp_nat_mul]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.2
  rw [subsampleSignal_sq]
  have hp : (0 : ℝ) < 16 * (1 + (k : ℝ)) := by positivity
  push_cast
  rw [← mul_div_assoc, mul_one, div_le_iff₀ hp]
  nlinarith [show (0 : ℝ) ≤ d by positivity]

private theorem subsampleBiasedLaw_mean {d : ℕ} (k : ℕ) (v : VectorSignRecord d) :
    (∫ x, vectorSignRecordValue x ∂subsampleBiasedLaw k v) = subsampleSignal k • vectorSignRecordValue v := by
  ext j
  let B (i : Fin d) := bernoulliSignLaw (subsampleSignal k * vectorSignRecordValue v i)
    (abs_subsampleSignParameter v k i)
  have hI : Integrable vectorSignRecordValue (subsampleBiasedLaw k v) :=
    (MemLp.of_bound (measurable_of_finite vectorSignRecordValue).aestronglyMeasurable
      (Real.sqrt d) (Filter.Eventually.of_forall fun x => (vectorSignRecordValue_norm x).le)).integrable
        (by norm_num : (1 : ℝ≥0∞) ≤ 1)
  have hJ := (EuclideanSpace.proj j).integral_comp_comm hI
  change (∫ x : VectorSignRecord d, (if x j then (1 : ℝ) else -1) ∂subsampleBiasedLaw k v) =
    (∫ x, vectorSignRecordValue x ∂subsampleBiasedLaw k v) j at hJ
  rw [← hJ]
  change (∫ x : VectorSignRecord d, (if x j then (1 : ℝ) else -1) ∂Measure.pi B) =
    subsampleSignal k * vectorSignRecordValue v j
  have hpr := measurePreserving_eval B j
  have hmap := integral_map (μ := Measure.pi B) (φ := Function.eval j)
    (f := fun b : Bool => if b then (1 : ℝ) else -1) hpr.measurable.aemeasurable
    (measurable_of_finite _).aestronglyMeasurable
  rw [hpr.map_eq] at hmap
  rw [← hmap]
  dsimp only [B]
  rw [bernoulliSignLaw, integral_bernoulliMeasure]
  simp only [bernoulliSignParameter, if_true, Bool.false_eq_true, if_false, smul_eq_mul]
  ring

private theorem wrongSigns_loss_ge {d : ℕ} (k : ℕ) (v : VectorSignRecord d)
    (z : E d) (hz : z ∉ accurateSigns v) :
    (d : ℝ) / 8 * subsampleSignal k ^ 2 ≤ ‖z - subsampleSignal k • vectorSignRecordValue v‖ ^ 2 := by
  classical
  change ¬ (hammingDist v (guessSigns z) : ℝ) < (d : ℝ) / 8 at hz
  have hz' := le_of_not_gt hz
  rw [EuclideanSpace.real_norm_sq_eq]
  apply (mul_le_mul_of_nonneg_right hz' (sq_nonneg _)).trans
  rw [hammingDist, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro j _
  by_cases h : v j = guessSigns z j
  · simp only [h, not_true_eq_false, ne_eq, if_false]
    positivity
  · rw [ite_eq_left h]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    by_cases hj : 0 ≤ z j
    · have hv : v j = false := by
        cases hx : v j
        · rfl
        · exact (h (by simp [guessSigns, hj, hx])).elim
      simp only [vectorSignRecordValue_apply, hv, Bool.false_eq_true, if_false]
      nlinarith [mul_nonneg hj (subsampleSignal_pos k).le, sq_nonneg (z j)]
    · have hv : v j = true := by
        cases hx : v j
        · exact (h (by simp [guessSigns, hj, hx])).elim
        · rfl
      simp only [vectorSignRecordValue_apply, hv, if_true, mul_one]
      have hneg : z j ≤ 0 := le_of_not_ge hj
      nlinarith [mul_nonneg (neg_nonneg.mpr hneg) (subsampleSignal_pos k).le, sq_nonneg (z j)]

private theorem privateGroup_accurateSigns_le {d k n : ℕ} (hd : 0 < d) (hk : k ≤ n)
    {ε : ℝ} (hε : 0 ≤ ε) (hdim : 16 * (n - k : ℕ) * ε ≤ (d : ℝ))
    (Q : UniformSubsampleProcedure (VectorSignRecord d) (E d) k n) (hQ : Q.IsConditionallyPure ε) :
    ∃ v : VectorSignRecord d,
      iidOutputLaw (Q.release hk) (subsampleBiasedLaw k v) (accurateSigns v) ≤
        ENNReal.ofReal (Real.exp (-(3 * (d : ℝ)) / 64)) := by
  let r₀ : Dataset (VectorSignRecord d) (n - k) := fun _ _ => false
  let K := (Q.publicReference hk r₀).kernel
  let ν := iidLaw (iidLaw fairSign d) k
  let R : Measure (E d) := K ∘ₘ ν
  letI : IsMarkovKernel K := inferInstance
  letI : IsProbabilityMeasure R := by dsimp [R]; infer_instance
  obtain ⟨v, hv⟩ := exists_small_accurateSigns_reference hd R
  let P := subsampleBiasedLaw k v
  let μ := iidLaw P k
  let B : Set (Dataset (VectorSignRecord d) k × E d) := Prod.snd ⁻¹' accurateSigns v
  have hB : MeasurableSet B := (accurateSigns_measurable v).preimage measurable_snd
  have hM : renyiMoment secondOrder μ ν ≤ ENNReal.ofReal (Real.exp ((d : ℝ) / 16)) :=
    subsampleBiasedLaw_public_moment k v
  have hfinite : renyiMoment secondOrder μ ν ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hM
  have hac : μ ≪ ν := by
    by_contra h
    exact hfinite ((renyiMoment_eq_top_iff _ _ _).2 (Or.inl h))
  have hdom := Q.release_iid_event_le_publicReference hk hε hQ P r₀ (accurateSigns_measurable v)
  have hs := sq_event_le_secondMoment (μ ⊗ₘ K) (ν ⊗ₘ K) (hac.compProd_left K) hB
  rw [renyiMoment_compProd] at hs
  have hmu : (μ ⊗ₘ K) B = (K ∘ₘ μ) (accurateSigns v) := by
    rw [← Measure.snd_compProd, Measure.snd, Measure.map_apply measurable_snd (accurateSigns_measurable v)]
  have hν : (ν ⊗ₘ K) B = R (accurateSigns v) := by
    change _ = (K ∘ₘ ν) (accurateSigns v)
    rw [← Measure.snd_compProd, Measure.snd, Measure.map_apply measurable_snd (accurateSigns_measurable v)]
  rw [hmu, hν] at hs
  have h2 : ((K ∘ₘ μ) (accurateSigns v)) ^ 2 ≤
      ENNReal.ofReal (Real.exp (-(7 * (d : ℝ)) / 32)) := by
    apply hs.trans
    refine (mul_le_mul' hM hv).trans_eq ?_
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 2
    ring
  have h3 : (K ∘ₘ μ) (accurateSigns v) ≤ ENNReal.ofReal (Real.exp (-(7 * (d : ℝ)) / 64)) := by
    by_contra! ht
    have hb := ENNReal.pow_lt_pow_left (show (2 : ℕ) ≠ 0 by decide) ht
    rw [← ENNReal.ofReal_pow (Real.exp_nonneg _), ← Real.exp_nat_mul] at hb
    have he : ((2 : ℕ) : ℝ) * (-(7 * (d : ℝ)) / 64) = -(7 * (d : ℝ)) / 32 := by norm_num; ring
    rw [he] at hb
    exact (not_lt_of_ge h2) hb
  refine ⟨v, hdom.trans ?_⟩
  have hεd : (n - k : ℕ) * ε ≤ (d : ℝ) / 16 := by linarith
  have hf : approxDPFactor ((n - k : ℕ) * ε) ≤ ENNReal.ofReal (Real.exp ((d : ℝ) / 16)) :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hεd)
  refine (mul_le_mul' hf h3).trans_eq ?_
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  congr 2
  ring

/-- Every conditional pure release has a sign-cube population with risk of
order `d/(1+k)` whenever the remaining pure budget is at most `d/16`.
The hard population has independent sign coordinates. -/
theorem vectorSignSubsamplePure_risk_lower {d k n : ℕ} (hd : 0 < d) (hk : k ≤ n)
    {ε : ℝ} (hε : 0 ≤ ε) (hdim : 16 * (n - k : ℕ) * ε ≤ (d : ℝ))
    (Q : UniformSubsampleProcedure (VectorSignRecord d) (E d) k n) (hQ : Q.IsConditionallyPure ε) :
    ∃ P : ProbabilityMeasure (VectorSignRecord d),
      ENNReal.ofReal ((1 - Real.exp (-(3 : ℝ) / 64)) / 128 * ((d : ℝ) / (1 + (k : ℝ)))) ≤
        mechanismRisk (Q.release hk) (iidLaw (P : Measure (VectorSignRecord d)) n)
          (fun z => ENNReal.ofReal (‖z - ∫ x, vectorSignRecordValue x ∂(P : Measure _)‖ ^ 2)) := by
  obtain ⟨v, hv⟩ := privateGroup_accurateSigns_le hd hk hε hdim Q hQ
  let P := subsampleBiasedLaw k v
  let M := Q.release hk
  let b := (d : ℝ) / 8 * subsampleSignal k ^ 2
  let A := (accurateSigns v)ᶜ
  let W := iidOutputLaw M P
  have hA : MeasurableSet A := (accurateSigns_measurable v).compl
  refine ⟨⟨P, inferInstance⟩, ?_⟩
  have he : (1 - Real.exp (-(3 : ℝ) / 64)) / 128 * ((d : ℝ) / (1 + (k : ℝ))) =
      b * (1 - Real.exp (-(3 : ℝ) / 64)) := by
    rw [show b = (d : ℝ) / 8 * subsampleSignal k ^ 2 from rfl, subsampleSignal_sq]
    field_simp
    ring
  change ENNReal.ofReal _ ≤ mechanismRisk M (iidLaw P n)
    (fun z => ENNReal.ofReal (‖z - ∫ x, vectorSignRecordValue x ∂subsampleBiasedLaw k v‖ ^ 2))
  rw [he, ENNReal.ofReal_mul (by dsimp [b]; positivity), subsampleBiasedLaw_mean,
    mechanismRisk_iidOutputLaw _ _ _ (by fun_prop)]
  have hdim' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hbad : ENNReal.ofReal (1 - Real.exp (-(3 : ℝ) / 64)) ≤ W A := by
    change ENNReal.ofReal (1 - Real.exp (-(3 : ℝ) / 64)) ≤ W (accurateSigns v)ᶜ
    rw [measure_compl (accurateSigns_measurable v) (measure_ne_top _ _), measure_univ,
      ENNReal.ofReal_sub _ (Real.exp_nonneg _), ENNReal.ofReal_one]
    apply tsub_le_tsub_left
    exact hv.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith)))
  calc
    _ ≤ ENNReal.ofReal b * W A := mul_le_mul_right hbad _
    _ = ∫⁻ z, A.indicator (fun _ => ENNReal.ofReal b) z ∂W := by
      rw [lintegral_indicator hA, lintegral_const, Measure.restrict_apply MeasurableSet.univ,
        Set.univ_inter]
    _ ≤ _ := by
      apply lintegral_mono
      intro z
      by_cases hz : z ∈ A
      · rw [Set.indicator_of_mem hz]
        exact ENNReal.ofReal_le_ofReal (wrongSigns_loss_ge k v z hz)
      · simp [hz]

/-- Within-class minimax risk over iid populations on the stated record domain. -/
def vectorSubsamplePureMinimaxRisk {X : Type*} [MeasurableSpace X] {d k n : ℕ}
    (f : X → E d) (hk : k ≤ n) (ε : ℝ) : ℝ≥0∞ :=
  ⨅ Q : {Q : UniformSubsampleProcedure X (E d) k n // Q.IsConditionallyPure ε},
    ⨆ P : ProbabilityMeasure X,
      quadraticRisk (Q.val.release hk) (iidLaw (P : Measure X) n)
        (ContinuousLinearMap.id ℝ (E d)) (∫ x, f x ∂(P : Measure X))

def subsamplePureLowerConstant : ℝ := (1 - Real.exp (-(3 : ℝ) / 64)) / 128

private theorem subsamplePureLowerConstant_pos : 0 < subsamplePureLowerConstant := by
  unfold subsamplePureLowerConstant
  exact div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))) (by norm_num)

private theorem subsample_identityQuadraticLoss_eq {d : ℕ} (θ : E d) :
    quadraticLoss (ContinuousLinearMap.id ℝ (E d)) θ =
      fun z => ENNReal.ofReal (‖z - θ‖ ^ 2) := by
  funext z
  simp [quadraticLoss]

private theorem vectorSubsamplePureMinimaxRisk_upper {X : Type*} [MeasurableSpace X] {d k n : ℕ}
    (f : X → E d) (hf : Measurable f) (hk : k ≤ n) {ε B : ℝ} (hε : 0 ≤ ε)
    (hB : 0 ≤ B) (hfB : ∀ x, ‖f x‖ ≤ B) :
    vectorSubsamplePureMinimaxRisk f hk ε ≤ ENNReal.ofReal (2 * B ^ 2 / (1 + (k : ℝ))) := by
  let Q : UniformSubsampleProcedure X (E d) k n := UniformSubsampleProcedure.sampleMean f hf
  have hQ : Q.IsConditionallyPure ε := UniformSubsampleProcedure.sampleMean_isConditionallyPure f hf hε
  unfold vectorSubsamplePureMinimaxRisk
  refine iInf_le_of_le ⟨Q, hQ⟩ (iSup_le fun P => ?_)
  simpa only [Q, quadraticRisk, subsample_identityQuadraticLoss_eq] using
    UniformSubsampleProcedure.sampleMean_risk_le hk f hf hB hfB P

private theorem vectorSubsamplePureMinimaxRisk_lower_embedding {X : Type*} [MeasurableSpace X]
    {d k n : ℕ} (hd : 0 < d) (hk : k ≤ n) {ε s : ℝ} (hε : 0 ≤ ε)
    (hdim : 16 * (n - k : ℕ) * ε ≤ (d : ℝ))
    (f : X → E d) (hf : Measurable f) (u : VectorSignRecord d → X) (hu : Measurable u)
    (hs : 0 < s) (hfu : ∀ x, f (u x) = s • vectorSignRecordValue x) :
    ENNReal.ofReal (s ^ 2) * ENNReal.ofReal (subsamplePureLowerConstant * ((d : ℝ) / (1 + (k : ℝ)))) ≤
      vectorSubsamplePureMinimaxRisk f hk ε := by
  unfold vectorSubsamplePureMinimaxRisk
  apply le_iInf
  intro Q
  let F (z : E d) := s⁻¹ • z
  have hF : Measurable F := by fun_prop
  let N := Q.val.transform u hu F hF
  have hN : N.IsConditionallyPure ε := Q.val.transform_isConditionallyPure u hu F hF hε Q.property
  obtain ⟨P, hP⟩ := vectorSignSubsamplePure_risk_lower hd hk hε hdim N hN
  let R : ProbabilityMeasure X := P.map u
  have hμ :
      (∫ x, f x ∂(R : Measure X)) = s • (∫ x, vectorSignRecordValue x ∂(P : Measure _)) := by
    change (∫ x, f x ∂(P : Measure _).map u) = _
    rw [integral_map hu.aemeasurable hf.aestronglyMeasurable]
    simp_rw [hfu, integral_smul]
  refine (mul_le_mul_right hP (ENNReal.ofReal (s ^ 2))).trans ?_
  refine le_iSup_of_le R ?_
  rw [show N.release hk = (((Q.val.release hk).mapRecords u hu).postprocess F hF) from
    Q.val.transform_release hk u hu F hF]
  have h := quadraticRisk_mapRecords_postprocess_le (Q.val.release hk) (P : Measure _) u hu F hF
    (ContinuousLinearMap.id ℝ (E d)) (ContinuousLinearMap.id ℝ (E d))
    (∫ x, vectorSignRecordValue x ∂(P : Measure _)) (∫ x, f x ∂(R : Measure _))
    (ENNReal.ofReal (s ^ 2)) (fun z => by
      simp only [quadraticLoss, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, hμ]
      rw [← ENNReal.ofReal_mul (sq_nonneg s)]
      apply ENNReal.ofReal_le_ofReal
      have hz : s • (F z - ∫ x, vectorSignRecordValue x ∂(P : Measure _)) =
          z - s • ∫ x, vectorSignRecordValue x ∂(P : Measure _) := by
        simp only [F, smul_sub, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
      rw [← hz, norm_smul, Real.norm_eq_abs, abs_of_pos hs, mul_pow])
  have hR : (R : Measure X) = (P : Measure _).map u := rfl
  simpa only [quadraticRisk, subsample_identityQuadraticLoss_eq, ← hR] using h

/-- Matching rates for pure DP after uniform subsampling at every subset
size, including zero. All model evaluations allow arbitrary iid populations. -/
theorem vectorSubsamplePureMinimaxRisk_rate {d k n : ℕ} (hd : 0 < d) (hk : k ≤ n)
    {ε : ℝ} (hε : 0 ≤ ε) (hdim : 16 * (n - k : ℕ) * ε ≤ (d : ℝ)) :
    0 < subsamplePureLowerConstant ∧
      ENNReal.ofReal (subsamplePureLowerConstant * ((d : ℝ) / (1 + (k : ℝ)))) ≤
        vectorSubsamplePureMinimaxRisk (vectorSignRecordValue (d := d)) hk ε ∧
      vectorSubsamplePureMinimaxRisk (vectorSignRecordValue (d := d)) hk ε ≤
        ENNReal.ofReal (2 * (d : ℝ) / (1 + (k : ℝ))) ∧
      ENNReal.ofReal (subsamplePureLowerConstant * ((d : ℝ) / (1 + (k : ℝ)))) ≤
        vectorSubsamplePureMinimaxRisk (fun x : VectorCubeRecord d => x.val) hk ε ∧
      vectorSubsamplePureMinimaxRisk (fun x : VectorCubeRecord d => x.val) hk ε ≤
        ENNReal.ofReal (2 * (d : ℝ) / (1 + (k : ℝ))) ∧
      ENNReal.ofReal (subsamplePureLowerConstant / (1 + (k : ℝ))) ≤
        vectorSubsamplePureMinimaxRisk (fun x : VectorBallRecord d => x.val) hk ε ∧
      vectorSubsamplePureMinimaxRisk (fun x : VectorBallRecord d => x.val) hk ε ≤
        ENNReal.ofReal (2 / (1 + (k : ℝ))) := by
  refine ⟨subsamplePureLowerConstant_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using vectorSubsamplePureMinimaxRisk_lower_embedding hd hk hε hdim
      (vectorSignRecordValue (d := d)) (measurable_of_finite _) id measurable_id zero_lt_one
      (fun x => by simp)
  · simpa [Real.sq_sqrt (show (0 : ℝ) ≤ d by positivity)] using
      vectorSubsamplePureMinimaxRisk_upper (vectorSignRecordValue (d := d))
        (measurable_of_finite _) hk hε (Real.sqrt_nonneg d) (fun x => (vectorSignRecordValue_norm x).le)
  · let u (x : VectorSignRecord d) : VectorCubeRecord d :=
      ⟨vectorSignRecordValue x, fun j => (vectorSignRecordValue_abs x j).le⟩
    simpa using vectorSubsamplePureMinimaxRisk_lower_embedding hd hk hε hdim
      Subtype.val measurable_subtypeVal u (measurable_of_finite _) zero_lt_one (fun x => by simp [u])
  · simpa [Real.sq_sqrt (show (0 : ℝ) ≤ d by positivity)] using
      vectorSubsamplePureMinimaxRisk_upper (fun x : VectorCubeRecord d => x.val)
        measurable_subtypeVal hk hε (Real.sqrt_nonneg d) vectorCubeRecord_norm_le
  · have hdR : (0 : ℝ) < d := by exact_mod_cast hd
    let s := (Real.sqrt (d : ℝ))⁻¹
    let u (x : VectorSignRecord d) : VectorBallRecord d :=
      ⟨s • vectorSignRecordValue x, by
        rw [norm_smul, vectorSignRecordValue_norm, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
        exact (inv_mul_cancel₀ (Real.sqrt_pos.2 hdR).ne').le⟩
    have hl := vectorSubsamplePureMinimaxRisk_lower_embedding hd hk hε hdim
      Subtype.val measurable_subtypeVal u (measurable_of_finite _) (inv_pos.mpr (Real.sqrt_pos.2 hdR))
      (fun _ => rfl)
    have hs : s ^ 2 = (d : ℝ)⁻¹ := by dsimp [s]; rw [inv_pow, Real.sq_sqrt hdR.le]
    rw [hs, ← ENNReal.ofReal_mul (inv_nonneg.mpr hdR.le)] at hl
    have he : (d : ℝ)⁻¹ * (subsamplePureLowerConstant * ((d : ℝ) / (1 + (k : ℝ)))) =
        subsamplePureLowerConstant / (1 + (k : ℝ)) := by field_simp
    rwa [he] at hl
  · simpa using vectorSubsamplePureMinimaxRisk_upper (fun x : VectorBallRecord d => x.val)
      measurable_subtypeVal hk hε zero_le_one (fun x => x.property)

end FormalDP
