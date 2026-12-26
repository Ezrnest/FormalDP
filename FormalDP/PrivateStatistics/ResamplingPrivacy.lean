import FormalDP.Probability.UniformPMF
import FormalDP.PrivateStatistics.ReplicatedRelease
import FormalDP.Privacy.ApproximateDPReconstruction
import FormalDP.Statistics.Decision.Risk
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Two directed group comparisons against a common resampling law. -/

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP

variable {X Y : Type*} [MeasurableSpace X] [Fintype X] [MeasurableSingletonClass X]
  [MeasurableSpace Y] {n : ℕ}

private def replaceByMask (u : X) (mask : Dataset Bool n) (S : Dataset X n) : Dataset X n :=
  fun i => if mask i then u else S i

omit [MeasurableSpace X] [Fintype X] [MeasurableSingletonClass X] in
private theorem replaceByMask_changeCount_le (u : X) (mask : Dataset Bool n) (S : Dataset X n) :
    datasetChangeCount (replaceByMask u mask S) S ≤ (bernoulliPositiveCount mask).val := by
  classical
  unfold datasetChangeCount bernoulliPositiveCount
  simp only [Fintype.card_subtype]
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  by_contra hn
  exact hi (by simp [replaceByMask, hn])

private def replacementCell (Q : Measure X) (u : X) (b : Bool) : Measure X :=
  if b then Measure.dirac u else Q

private instance (Q : Measure X) [IsProbabilityMeasure Q] (u : X) (b : Bool) :
    IsProbabilityMeasure (replacementCell Q u b) := by
  cases b <;> simp [replacementCell] <;> infer_instance

omit [Fintype X] in
private theorem replacementCell_mix (Q : Measure X) [IsProbabilityMeasure Q]
    (u : X) (p : Icc (0 : ℝ) 1) :
    cellKernel (replacementCell Q u) ∘ₘ bernoulliMeasure true false p =
      ENNReal.ofReal (p : ℝ) • Measure.dirac u + ENNReal.ofReal (1 - (p : ℝ)) • Q := by
  classical
  ext A hA
  rw [Measure.bind_apply hA (Kernel.aemeasurable _), lintegral_fintype, Fintype.sum_bool]
  simp only [smul_eq_mul, Measure.add_apply, Measure.smul_apply]
  change Measure.dirac u A * bernoulliMeasure true false p {true} +
      Q A * bernoulliMeasure true false p {false} = _
  rw [bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton false) (by simp) (by simp),
    bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true) (by simp) (by simp),
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
    unitInterval.coe_toNNReal, unitInterval.coe_toNNReal]
  simp [unitInterval.symm, add_comm, mul_comm]

private theorem replacementCell_dataset (Q : Measure X) [IsProbabilityMeasure Q]
    (u : X) (mask : Dataset Bool n) :
    cellDatasetKernel (replacementCell Q u) mask = (iidLaw Q n).map (replaceByMask u mask) := by
  let f (i : Fin n) (x : X) := if mask i then u else x
  have hf (i : Fin n) : Measurable (f i) := measurable_of_finite _
  have hm (i : Fin n) : Q.map (f i) = replacementCell Q u (mask i) := by
    cases h : mask i
    · simp [f, h, replacementCell]
    · simp [f, h, replacementCell, Measure.map_const]
  haveI (i : Fin n) : IsProbabilityMeasure (Q.map (f i)) := (Measure.isProbabilityMeasure_map_iff (hf i).aemeasurable).mpr inferInstance
  change Measure.pi (fun i : Fin n => replacementCell Q u (mask i)) =
    (Measure.pi (fun _ : Fin n => Q)).map (fun S i => f i (S i))
  rw [Measure.pi_map_pi (fun i => (hf i).aemeasurable)]
  simp_rw [hm]

private theorem comp_event_real_finite {A : Type*} [MeasurableSpace A] [Fintype A]
    [MeasurableSingletonClass A] (Q : Measure A) [IsProbabilityMeasure Q]
    (K : Kernel A Y) [IsMarkovKernel K] {B : Set Y} (hB : MeasurableSet B) :
    (K ∘ₘ Q).real B = ∫ x, (K x).real B ∂Q := by
  rw [measureReal_def, Measure.bind_apply hB K.aemeasurable, lintegral_fintype,
    ENNReal.toReal_sum, integral_fintype Integrable.of_finite]
  · simp only [smul_eq_mul, measureReal_def, ENNReal.toReal_mul, mul_comm]
  · intro x _
    exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)

private theorem exp_count_integral (p : Icc (0 : ℝ) 1) (ε : ℝ) :
    (∫ mask : Dataset Bool n, Real.exp (((bernoulliPositiveCount mask).val : ℝ) * ε)
      ∂bernoulliSampleLaw n p) =
      (1 + (p : ℝ) * (Real.exp ε - 1)) ^ n := by
  let f (k : Fin (n + 1)) := Real.exp ((k.val : ℝ) * ε)
  change (∫ mask, f (bernoulliPositiveCount mask) ∂bernoulliSampleLaw n p) = _
  rw [← integral_map (measurable_of_finite bernoulliPositiveCount).aemeasurable
    (measurable_of_finite f).aestronglyMeasurable, integral_fintype Integrable.of_finite,
    ← bernoulliCountMass_expMoment n (p : ℝ) ε]
  apply Finset.sum_congr rfl
  intro k _
  rw [smul_eq_mul, measureReal_def, bernoulliSampleLaw_map_positiveCount_singleton,
    ENNReal.toReal_ofReal (bernoulliCountMass_nonneg n p.property.1 p.property.2 k)]

set_option maxHeartbeats 2200000 in
/-- Under a record-private mechanism, replacing each independent base draw
by a fixed record with independent probability (p) gives two directed bounds
relative to the unmodified sample. The factors use the full binomial moment. -/
theorem iidReplacement_reference_bounds (M : Mechanism X Y n) {ε δ : ℝ}
    (hM : IsApproxDP M ε δ) (hε : 0 < ε) (hδ : 0 ≤ δ)
    (Q : Measure X) [IsProbabilityMeasure Q] (u : X) (p : Icc (0 : ℝ) 1)
    (B : Set Y) (hB : MeasurableSet B) :
    let q := δ / (Real.exp ε - 1)
    let cPlus := (1 + (p : ℝ) * (Real.exp ε - 1)) ^ n
    let cMinus := (1 + (p : ℝ) * (Real.exp (-ε) - 1)) ^ n
    let P₀ := (iidOutputLaw M Q).real B
    let P := (iidOutputLaw M
      (ENNReal.ofReal (p : ℝ) • Measure.dirac u + ENNReal.ofReal (1 - (p : ℝ)) • Q)).real B
    cMinus * P₀ - q * (1 - cMinus) ≤ P ∧ P ≤ cPlus * P₀ + q * (cPlus - 1) := by
  classical
  dsimp only
  let q := δ / (Real.exp ε - 1)
  let P₀ := (iidOutputLaw M Q).real B
  let μ := bernoulliSampleLaw n p
  let R := replacementCell Q u
  let F (mask : Dataset Bool n) := ((M.kernel ∘ₖ cellDatasetKernel R) mask).real B
  let k (mask : Dataset Bool n) := ((bernoulliPositiveCount mask).val : ℝ)
  have hF (mask : Dataset Bool n) :
      F mask = ∫ S, (M.kernel (replaceByMask u mask S)).real B ∂iidLaw Q n := by
    change ((M.kernel ∘ₘ cellDatasetKernel R mask)).real B = _
    rw [comp_event_real_finite _ _ hB, replacementCell_dataset,
      integral_map (measurable_of_finite _).aemeasurable (measurable_of_finite _).aestronglyMeasurable]
  have hP₀ : P₀ = ∫ S, (M.kernel S).real B ∂iidLaw Q n :=
    comp_event_real_finite _ _ hB
  have hP : (iidOutputLaw M
      (ENNReal.ofReal (p : ℝ) • Measure.dirac u + ENNReal.ofReal (1 - (p : ℝ)) • Q)).real B =
      ∫ mask, F mask ∂μ := by
    rw [← replacementCell_mix Q u p]
    change (M.kernel ∘ₘ iidLaw (cellKernel R ∘ₘ bernoulliMeasure true false p) n).real B = _
    rw [← cellDatasetKernel_iidLaw, Measure.comp_assoc, comp_event_real_finite _ _ hB]
    rfl
  have hc (c : ℝ) : (∫ _ : Dataset X n, c ∂iidLaw Q n) = c := by simp
  have hu (mask : Dataset Bool n) :
      F mask ≤ Real.exp (k mask * ε) * P₀ + q * (Real.exp (k mask * ε) - 1) := by
    rw [hF, hP₀, ← integral_const_mul, ← hc (q * _),
      ← integral_add (Integrable.of_finite) (Integrable.of_finite)]
    apply integral_mono Integrable.of_finite Integrable.of_finite
    intro S
    have h := hM.changeCount_real_le_of_le M hε.le hδ (replaceByMask u mask S) S
      (replaceByMask_changeCount_le u mask S) B hB
    simp only [ite_eq_right hε.ne'] at h
    simpa only [q, k, div_mul_eq_mul_div] using h
  have hl (mask : Dataset Bool n) :
      Real.exp (k mask * (-ε)) * P₀ - q * (1 - Real.exp (k mask * (-ε))) ≤ F mask := by
    rw [hF, hP₀, ← integral_const_mul, ← hc (q * _),
      ← integral_sub (Integrable.of_finite) (Integrable.of_finite)]
    apply integral_mono Integrable.of_finite Integrable.of_finite
    intro S
    have h := hM.changeCount_real_le_of_le M hε.le hδ S (replaceByMask u mask S)
      (k := (bernoulliPositiveCount mask).val) (by
        rw [datasetChangeCount_symm]
        exact replaceByMask_changeCount_le u mask S) B hB
    simp only [ite_eq_right hε.ne', ← div_mul_eq_mul_div] at h
    change (M.kernel S).real B ≤ Real.exp (k mask * ε) *
      (M.kernel (replaceByMask u mask S)).real B + q * (Real.exp (k mask * ε) - 1) at h
    rw [mul_neg, Real.exp_neg]
    have he := Real.exp_pos (k mask * ε)
    have hi := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr he.le)
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ he.ne', one_mul] at hi
    have heq : (Real.exp (k mask * ε))⁻¹ * (q * (Real.exp (k mask * ε) - 1)) =
        q * (1 - (Real.exp (k mask * ε))⁻¹) := by field_simp
    linarith only [hi, heq]
  have hLo := integral_mono (μ := μ) Integrable.of_finite Integrable.of_finite hl
  have hHi := integral_mono (μ := μ) Integrable.of_finite Integrable.of_finite hu
  simp only [integral_sub Integrable.of_finite Integrable.of_finite,
    integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul,
    integral_mul_const, integral_const, probReal_univ, one_smul] at hLo hHi
  change (∫ mask, Real.exp (k mask * (-ε)) ∂μ) * P₀ -
    q * (1 - ∫ mask, Real.exp (k mask * (-ε)) ∂μ) ≤ ∫ mask, F mask ∂μ at hLo
  change (∫ mask, F mask ∂μ) ≤ (∫ mask, Real.exp (k mask * ε) ∂μ) * P₀ +
    q * ((∫ mask, Real.exp (k mask * ε) ∂μ) - 1) at hHi
  rw [exp_count_integral] at hLo hHi
  rw [hP]
  exact ⟨hLo, hHi⟩

private def retainedLabels {m : ℕ} (j : Fin m) (hm : 2 ≤ m) : PMF (Fin m) :=
  uniformOfFinset (Finset.univ.erase j) (by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    omega)

private theorem uniformLabel_split {m : ℕ} [NeZero m] (j : Fin m) (hm : 2 ≤ m) :
    (uniformOfFintype (Fin m)).toMeasure =
      ENNReal.ofReal ((m : ℝ)⁻¹) • Measure.dirac j +
        ENNReal.ofReal (1 - (m : ℝ)⁻¹) • (retainedLabels j hm).toMeasure := by
  classical
  apply Measure.ext_of_singleton
  intro a
  have hm' : 1 < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
  have hq : 0 ≤ 1 - (m : ℝ)⁻¹ :=
    sub_nonneg.mpr (inv_le_one_of_one_le₀ hm'.le)
  have hcard : ((Finset.univ : Finset (Fin m)).erase j).card = m - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), uniformOfFintype_apply,
    Fintype.card_fin, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), Measure.dirac_apply']
  · by_cases haj : a = j
    · subst a
      have he : retainedLabels j hm j = 0 := by
        unfold retainedLabels
        simp [uniformOfFinset_apply]
      rw [he, mul_zero, add_zero, ENNReal.ofReal_inv_of_pos (by positivity : 0 < (m : ℝ)),
        ENNReal.ofReal_natCast]
      simp
    · have he : retainedLabels j hm a = (((Finset.univ : Finset (Fin m)).erase j).card : ℝ≥0∞)⁻¹ := by
        unfold retainedLabels
        simp [uniformOfFinset_apply, Finset.mem_erase, haj]
      rw [he, hcard]
      simp only [Set.indicator_apply, Set.mem_singleton_iff, Ne.symm haj, if_false, mul_zero, zero_add]
      have hc : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - 1 by omega)
      rw [← ENNReal.ofReal_natCast (m - 1), ← ENNReal.ofReal_inv_of_pos hc,
        ← ENNReal.ofReal_mul hq, Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one]
      have he : (1 - (m : ℝ)⁻¹) * ((m : ℝ) - 1)⁻¹ = (m : ℝ)⁻¹ := by
        field_simp [sub_ne_zero.mpr hm'.ne']
      rw [he, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]
  · exact measurableSet_singleton _

/-- Exact common-reference privacy for uniform resampling with replacement.
At positive multiplicative budget, the new additive allowance is the new
multiplicative excess times the original relative allowance. -/
theorem replicatedAveragedMechanism_isApproxDP {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    (M : Mechanism X Y n) {ε δ : ℝ} (hM : IsApproxDP M ε δ) (hε : 0 < ε) (hδ : 0 ≤ δ) :
    let cPlus := (1 + (m : ℝ)⁻¹ * (Real.exp ε - 1)) ^ n
    let cMinus := (1 + (m : ℝ)⁻¹ * (Real.exp (-ε) - 1)) ^ n
    let a := cPlus / cMinus - 1
    IsApproxDP (replicatedAveragedMechanism (m := m) M) (Real.log (cPlus / cMinus))
      (δ / (Real.exp ε - 1) * a) := by
  dsimp only
  intro S T hST B hB
  obtain ⟨j, _, hother⟩ := hST
  let Q := (retainedLabels j hm).toMeasure.map S
  haveI : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).mpr inferInstance
  let p : Icc (0 : ℝ) 1 :=
    ⟨(m : ℝ)⁻¹, by positivity, inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ m by omega))⟩
  have hsplit (U : Dataset X m) (hU : ∀ i, i ≠ j → U i = S i) :
      empiricalRowLaw U = ENNReal.ofReal (p : ℝ) • Measure.dirac (U j) +
        ENNReal.ofReal (1 - (p : ℝ)) • Q := by
    unfold empiricalRowLaw
    rw [uniformLabel_split j hm, Measure.map_add _ _ (measurable_of_finite _),
      Measure.map_smul _ (measurable_of_finite _).aemeasurable, Measure.map_smul _ (measurable_of_finite _).aemeasurable, Measure.map_dirac' (measurable_of_finite _)]
    congr 2
    apply Measure.map_congr
    have hmass : (retainedLabels j hm).toMeasure {j} = 0 := by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      unfold retainedLabels
      simp [uniformOfFinset_apply]
    change ∀ᵐ i ∂(retainedLabels j hm).toMeasure, U i = S i
    rw [ae_iff]
    apply le_antisymm _ bot_le
    refine (measure_mono ?_).trans_eq hmass
    intro i hi
    exact Set.mem_singleton_iff.mpr (not_not.mp (fun h => hi (hU i h)))
  have hS := iidReplacement_reference_bounds M hM hε hδ Q (S j) p B hB
  have hT := iidReplacement_reference_bounds M hM hε hδ Q (T j) p B hB
  rw [← hsplit S (fun _ _ => rfl)] at hS
  rw [← hsplit T (fun i hi => (hother i hi).symm)] at hT
  dsimp only at hS hT
  let cPlus := (1 + (p : ℝ) * (Real.exp ε - 1)) ^ n
  let cMinus := (1 + (p : ℝ) * (Real.exp (-ε) - 1)) ^ n
  let q := δ / (Real.exp ε - 1)
  have hcPlus : 1 ≤ cPlus := by
    dsimp [cPlus]
    apply one_le_pow₀
    linarith [mul_nonneg p.property.1 (sub_nonneg.mpr (Real.one_le_exp hε.le))]
  have hcMinus : 0 < cMinus := by
    have he : 1 + (p : ℝ) * (Real.exp (-ε) - 1) =
        (1 - (p : ℝ)) + (p : ℝ) * Real.exp (-ε) := by ring
    dsimp [cMinus]
    rw [he]
    exact pow_pos (add_pos_of_nonneg_of_pos (sub_nonneg.mpr p.property.2)
      (mul_pos (by dsimp [p]; positivity) (Real.exp_pos _))) _
  have hcMinus1 : cMinus ≤ 1 := by
    have hbase : 0 ≤ 1 + (p : ℝ) * (Real.exp (-ε) - 1) := by
      have h : 0 ≤ (1 - (p : ℝ)) + (p : ℝ) * Real.exp (-ε) :=
        add_nonneg (sub_nonneg.mpr p.property.2) (mul_nonneg p.property.1 (Real.exp_pos _).le)
      linarith
    dsimp [cMinus]
    apply pow_le_one₀ hbase
    linarith [mul_nonpos_of_nonneg_of_nonpos p.property.1
      (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hε.le)))]
  have hr : 1 ≤ cPlus / cMinus :=
    (one_le_div₀ hcMinus).mpr (hcMinus1.trans hcPlus)
  have hS' : (iidOutputLaw M (empiricalRowLaw S)).real B ≤
      cPlus * (iidOutputLaw M Q).real B + q * (cPlus - 1) := hS.2
  have hT' : cMinus * (iidOutputLaw M Q).real B - q * (1 - cMinus) ≤
      (iidOutputLaw M (empiricalRowLaw T)).real B := hT.1
  have hpr : (iidOutputLaw M (empiricalRowLaw S)).real B ≤
      (cPlus / cMinus) * (iidOutputLaw M (empiricalRowLaw T)).real B +
        q * (cPlus / cMinus - 1) := by
    have hscaled := mul_le_mul_of_nonneg_left hT' (zero_le_one.trans hr)
    rw [show cPlus / cMinus * (cMinus * (iidOutputLaw M Q).real B - q * (1 - cMinus)) =
        cPlus * (iidOutputLaw M Q).real B - q * (cPlus / cMinus - cPlus) by field_simp] at hscaled
    linarith only [hscaled, hS']
  rw [replicatedAveragedMechanism_apply M S, replicatedAveragedMechanism_apply M T]
  change iidOutputLaw M (empiricalRowLaw S) B ≤
    approxDPFactor (Real.log (cPlus / cMinus)) * iidOutputLaw M (empiricalRowLaw T) B +
      approxDPDefect (q * (cPlus / cMinus - 1))
  have hq : 0 ≤ q := div_nonneg hδ (sub_nonneg.mpr (Real.one_le_exp hε.le))
  rw [approxDPFactor, Real.exp_log (zero_lt_one.trans_le hr), approxDPDefect,
    ← ofReal_measureReal (measure_ne_top (iidOutputLaw M (empiricalRowLaw S)) B),
    ← ofReal_measureReal (measure_ne_top (iidOutputLaw M (empiricalRowLaw T)) B),
    ← ENNReal.ofReal_mul (zero_le_one.trans hr),
    ← ENNReal.ofReal_add (mul_nonneg (zero_le_one.trans hr) measureReal_nonneg)
      (mul_nonneg hq (sub_nonneg.mpr hr))]
  exact ENNReal.ofReal_le_ofReal hpr

/-- Quantitative privacy scales for the actual (m)-row reduction. The
resampled excess is at most one and the total multiplicative scale remains
comparable whenever (m\ge 6N(e^\epsilon-1)). -/
theorem resamplingPrivacyScale_bounds {m n : ℕ} (hm : 2 ≤ m)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hn : 0 < n)
    (hlarge : 6 * ((n : ℝ) * (Real.exp ε - 1)) ≤ m) :
    let A := (n : ℝ) * (Real.exp ε - 1)
    let cPlus := (1 + (m : ℝ)⁻¹ * (Real.exp ε - 1)) ^ n
    let cMinus := (1 + (m : ℝ)⁻¹ * (Real.exp (-ε) - 1)) ^ n
    let a := cPlus / cMinus - 1
    0 < a ∧ a ≤ 1 ∧ A / 2 ≤ (m : ℝ) * a ∧ (m : ℝ) * a ≤ 6 * A := by
  dsimp only
  let a := Real.exp ε - 1
  let x := (m : ℝ)⁻¹ * a
  let y := (m : ℝ)⁻¹ * (1 - Real.exp (-ε))
  let A := (n : ℝ) * a
  have hm' : 2 ≤ (m : ℝ) := by exact_mod_cast hm
  have hm0 : 0 < (m : ℝ) := by linarith
  have ha : 0 < a := by dsimp [a]; exact sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have ha2 : a ≤ 2 := by
    dsimp [a]
    linarith [Real.exp_le_exp.mpr hε1, Real.exp_one_lt_three]
  have hx : 0 < x := mul_pos (inv_pos.mpr hm0) ha
  have hx1 : x ≤ 1 := by
    dsimp [x]
    rw [← div_eq_inv_mul, div_le_one₀ hm0]
    linarith
  have hy0 : 0 ≤ y := mul_nonneg (inv_nonneg.mpr hm0.le)
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
  have hyx : y ≤ x := by
    dsimp [x, y, a]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h := Real.add_one_le_exp ε
    have h' := Real.add_one_le_exp (-ε)
    linarith
  have hyHalf : y ≤ 1 / 2 := by
    dsimp [y]
    rw [← div_eq_inv_mul]
    apply (div_le_iff₀ hm0).mpr
    linarith [Real.exp_pos (-ε)]
  have hy1 : 0 < 1 - y := by linarith
  let l := (n : ℝ) * (Real.log (1 + x) - Real.log (1 - y))
  have hLoLog : x / 2 ≤ Real.log (1 + x) := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr (by positivity : 0 < 1 + x))
    rw [Real.log_inv] at h
    have h' : x / 2 ≤ 1 - (1 + x)⁻¹ := by
      rw [show 1 - (1 + x)⁻¹ = x / (1 + x) by field_simp; ring]
      exact div_le_div_of_nonneg_left hx.le (by positivity) (by linarith)
    linarith
  have hHiLog : Real.log (1 + x) ≤ x := by
    have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + x)
    linarith
  have hLoY : 0 ≤ -Real.log (1 - y) :=
    neg_nonneg.mpr (Real.log_nonpos hy1.le (by linarith))
  have hHiY : -Real.log (1 - y) ≤ 2 * y := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hy1)
    rw [Real.log_inv, show (1 - y)⁻¹ - 1 = y / (1 - y) by field_simp; ring] at h
    exact h.trans (by
      apply (div_le_iff₀ hy1).mpr
      nlinarith only [mul_nonneg hy0 (show 0 ≤ 1 - 2 * y by linarith)])
  have hLo : A / ((m : ℝ) * 2) ≤ l := by
    have h := mul_le_mul_of_nonneg_left (show x / 2 ≤
      Real.log (1 + x) - Real.log (1 - y) by linarith) (Nat.cast_nonneg n)
    rw [show A / ((m : ℝ) * 2) = (n : ℝ) * (x / 2) by dsimp [A, x]; ring]
    exact h
  have hHi : l ≤ 3 * A / (m : ℝ) := by
    have h := mul_le_mul_of_nonneg_left (show Real.log (1 + x) - Real.log (1 - y) ≤
      3 * x by linarith) (Nat.cast_nonneg n)
    rw [show 3 * A / (m : ℝ) = (n : ℝ) * (3 * x) by dsimp [A, x]; ring]
    exact h
  have hpos : 0 < l := lt_of_lt_of_le (by dsimp [A]; positivity) hLo
  have hHalf : l ≤ 1 / 2 :=
    hHi.trans ((div_le_iff₀ hm0).mpr (by linarith only [hlarge]))
  have hexpHi : Real.exp l - 1 ≤ 2 * l := by
    have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
      (show 0 ≤ 1 - l by linarith) hpos.le (by ring : 1 - l + l = 1)
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at h
    nlinarith only [h, mul_nonneg hpos.le (sub_nonneg.mpr Real.exp_one_lt_three.le)]
  have heq : (1 + (m : ℝ)⁻¹ * (Real.exp ε - 1)) ^ n /
      (1 + (m : ℝ)⁻¹ * (Real.exp (-ε) - 1)) ^ n = Real.exp l := by
    have heY : 1 + (m : ℝ)⁻¹ * (Real.exp (-ε) - 1) = 1 - y := by dsimp [y]; ring
    rw [heY, ← Real.exp_log (div_pos (pow_pos (by positivity : 0 < 1 + x) _) (pow_pos hy1 _)),
      Real.log_div (pow_ne_zero _ (by positivity : 1 + x ≠ 0)) (pow_ne_zero _ hy1.ne'),
      Real.log_pow, Real.log_pow]
    congr 1
    dsimp [l, x, a]
    ring
  rw [heq]
  have hexpLo : l ≤ Real.exp l - 1 := by linarith [Real.add_one_le_exp l]
  refine ⟨hpos.trans_le hexpLo, by linarith, ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_left (hLo.trans hexpLo) hm0.le
    rw [show (m : ℝ) * (A / ((m : ℝ) * 2)) = A / 2 by field_simp] at h
    exact h
  · have h := mul_le_mul_of_nonneg_left (hexpHi.trans (mul_le_mul_of_nonneg_left hHi (by norm_num))) hm0.le
    rw [show (m : ℝ) * (2 * (3 * A / (m : ℝ))) = 6 * A by field_simp; ring] at h
    exact h

end FormalDP
