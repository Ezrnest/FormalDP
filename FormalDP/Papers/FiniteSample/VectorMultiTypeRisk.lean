import FormalDP.Papers.FiniteSample.VectorMultiTypePacking
import FormalDP.PrivateStatistics.FiniteLabelRecovery

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace FormalDP

private theorem exists_measurable_nearest_finite {U : Type*} [Fintype U] [Nonempty U]
    [MeasurableSpace U] {d : ℕ} (m : U → E d) :
    ∃ decode : E d → U, Measurable decode ∧
      ∀ z u, dist z (m (decode z)) ≤ dist z (m u) := by
  classical
  let e := Fintype.equivFin U
  let p (z : E d) (j : ℕ) : Prop :=
    ∃ h : j < Fintype.card U, ∀ u, dist z (m (e.symm ⟨j,h⟩)) ≤ dist z (m u)
  have hp (z : E d) : ∃ j, p z j := by
    obtain ⟨u, _, hu⟩ := Finset.exists_min_image (Finset.univ : Finset U)
      (fun u => dist z (m u)) Finset.univ_nonempty
    refine ⟨(e u).val, (e u).isLt, ?_⟩
    intro v
    simpa using hu v (Finset.mem_univ _)
  have hpMeas (j : ℕ) : MeasurableSet {z : E d | p z j} := by
    by_cases hj : j < Fintype.card U
    · let u := e.symm ⟨j,hj⟩
      have he : {z : E d | p z j} =
          ⋂ v : U, {z | dist z (m u) ≤ dist z (m v)} := by
        ext z
        simp only [mem_ofPred_eq, p, mem_iInter]
        exact ⟨fun ⟨_, hr⟩ => hr, fun hr => ⟨hj, hr⟩⟩
      rw [he]
      exact MeasurableSet.iInter fun v => measurableSet_le
        (continuous_id.dist continuous_const).measurable (continuous_id.dist continuous_const).measurable
    · have he : {z : E d | p z j} = ∅ := by
        ext z
        simp [p, hj]
      rw [he]
      exact MeasurableSet.empty
  let g : ℕ → U := fun j => if hj : j < Fintype.card U then e.symm ⟨j,hj⟩ else Classical.choice inferInstance
  let idx (z : E d) := Nat.find (hp z)
  have hi : Measurable idx := measurable_find hp hpMeas
  refine ⟨g ∘ idx, (measurable_of_countable g).comp hi, fun z u => ?_⟩
  obtain ⟨hz, hNear⟩ := Nat.find_spec (hp z)
  change dist z (m (g (idx z))) ≤ dist z (m u)
  simpa only [g, idx, dite_eq_left hz] using hNear u

/-- Nearest-neighbor decoding converts any uniform finite-label recovery
bound into a squared-error lower bound for at least one candidate. -/
theorem exists_metricSquaredLoss_lower_of_uniform_recovery
    {d k : ℕ} {J : Type*} [Fintype J] [Nonempty J] [DecidableEq J] [MeasurableSpace J]
    [MeasurableSingletonClass J]
    (μ : (Fin k → J) → E d) (Q : (Fin k → J) → Measure (E d))
    [∀ u, IsProbabilityMeasure (Q u)] {C e : ℝ} (hC : 0 ≤ C)
    (hsep : ∀ u v, 4 * C * (hammingDist u v : ℝ) ≤ ‖μ u - μ v‖ ^ 2)
    (hsuccess : ∀ (decode : E d → Fin k → J), Measurable decode → ∀ j : Fin k,
      (∑ u : Fin k → J, (Q u).real {z | decode z j = u j}) /
        (Fintype.card (Fin k → J) : ℝ) ≤ 1 - e) :
    ∃ u, ENNReal.ofReal (C * (k : ℝ) * e) ≤
      ∫⁻ z, metricSquaredLoss (μ u) z ∂Q u := by
  classical
  let U := Fin k → J
  obtain ⟨decode, hDecode, hNear⟩ := exists_measurable_nearest_finite μ
  let miss (u : U) (j : Fin k) : Set (E d) := {z | decode z j ≠ u j}
  have hmiss (u : U) (j : Fin k) : MeasurableSet (miss u j) :=
    (((measurable_pi_apply j).comp hDecode) (measurableSet_singleton (u j))).compl
  let cU : ℝ := Fintype.card U
  have hcU : 0 < cU := by
    dsimp [cU]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card U)
  have hFailure (j : Fin k) : cU * e ≤ ∑ u : U, (Q u).real (miss u j) := by
    have he (u : U) : (Q u).real (miss u j) = 1 - (Q u).real {z | decode z j = u j} := by
      have hs : MeasurableSet {z | decode z j = u j} :=
        ((measurable_pi_apply j).comp hDecode) (measurableSet_singleton (u j))
      have h := measureReal_add_measureReal_compl (μ := Q u) hs
      rw [probReal_univ] at h
      change (Q u).real {z | decode z j = u j} + (Q u).real (miss u j) = 1 at h
      linarith
    simp_rw [he, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h := (div_le_iff₀ hcU).1 (hsuccess decode hDecode j)
    change (∑ u : U, (Q u).real {z | decode z j = u j}) ≤ (1 - e) * cU at h
    change cU * e ≤ cU - _
    linarith
  have hAll : (∑ _ : U, (k : ℝ) * e) ≤ ∑ u : U, ∑ j : Fin k, (Q u).real (miss u j) := by
    calc
      _ = ∑ _ : Fin k, cU * e := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        unfold cU
        ring
      _ ≤ ∑ j : Fin k, ∑ u : U, (Q u).real (miss u j) :=
        Finset.sum_le_sum (fun j _ => hFailure j)
      _ = _ := Finset.sum_comm
  obtain ⟨u, _, hu⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hAll
  have hpoint (z : E d) : C * (hammingDist (decode z) u : ℝ) ≤ dist z (μ u)^2 := by
    have hTri : ‖μ (decode z) - μ u‖ ≤ 2 * dist z (μ u) := by
      rw [← dist_eq_norm]
      have ht := dist_triangle (μ (decode z)) z (μ u)
      rw [dist_comm (μ (decode z)) z] at ht
      linarith [hNear z u]
    have hT2 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hTri
    have hsep' := hsep (decode z) u
    nlinarith
  let indicator (j : Fin k) : E d → ℝ≥0∞ := (miss u j).indicator (fun _ => 1)
  have hIndMeas (j : Fin k) : Measurable (indicator j) := measurable_const.indicator (hmiss u j)
  have hIndEq (z : E d) : (∑ j : Fin k, indicator j z) = (hammingDist (decode z) u : ℝ≥0∞) := by
    have he (j : Fin k) : indicator j z = if decode z j ≠ u j then (1 : ℝ≥0∞) else 0 := by
      by_cases h : decode z j ≠ u j <;> simp [indicator, miss, h]
    simp_rw [he]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hammingDist]
  have hL : ENNReal.ofReal C * ∑ j : Fin k, Q u (miss u j) ≤
      ∫⁻ z, metricSquaredLoss (μ u) z ∂Q u := by
    calc
      _ = ∫⁻ z, ENNReal.ofReal C * ∑ j : Fin k, indicator j z ∂Q u := by
        rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ fun j _ => hIndMeas j),
          lintegral_finsetSum _ (fun j _ => hIndMeas j)]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        rw [show indicator j = (miss u j).indicator (fun _ => (1 : ℝ≥0∞)) from rfl,
          lintegral_indicator (hmiss u j), lintegral_const, Measure.restrict_apply MeasurableSet.univ,
          univ_inter, one_mul]
      _ ≤ _ := by
        apply lintegral_mono
        intro z
        change ENNReal.ofReal C * (∑ j : Fin k, indicator j z) ≤
          ENNReal.ofReal (dist z (μ u) ^ 2)
        rw [hIndEq, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hC]
        exact ENNReal.ofReal_le_ofReal (hpoint z)
  have hprob : ENNReal.ofReal ((k : ℝ) * e) ≤ ∑ j : Fin k, Q u (miss u j) := by
    refine (ENNReal.ofReal_le_ofReal hu).trans_eq ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => measureReal_nonneg)]
    exact Finset.sum_congr rfl (fun j _ => ofReal_measureReal (measure_ne_top _ _))
  refine ⟨u, le_trans ?_ hL⟩
  rw [mul_assoc, ENNReal.ofReal_mul hC]
  exact mul_le_mul_right hprob _

/-- A multi-type sign packing with at least one half of the labels missed
in expectation yields a finite-sample lower bound. -/
theorem vectorSignMinimaxRisk_multitype_packing_lower (d n k m : ℕ)
    (hd : 0 < d) (hk : 0 < k) (hm : 0 < m)
    (hsize : 2 * (k : ℝ) * Real.log m < (d : ℝ) / 288)
    (mass : Icc (0 : ℝ) 1) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hbudget : let p := mass.val / (k : ℝ)
      (1 + p * (Real.exp ε - 1)) ^ n / (m : ℝ) +
        (if ε = 0 then (n : ℝ) * p * δ
         else δ * ((1 + p * (Real.exp ε - 1)) ^ n - 1) / (Real.exp ε - 1)) ≤ 1 / 2) :
    ENNReal.ofReal ((d : ℝ) * mass.val ^ 2 / (192 * (k : ℝ))) ≤
      vectorSignMinimaxRisk d n ε δ := by
  classical
  letI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let U := Fin k → Fin m
  obtain ⟨x, hx⟩ := exists_vectorSign_multitype_packing d k m hd hm hsize
  let x₀ : VectorSignRecord d := fun _ => false
  let P (u : U) := multiTypePopulation hk mass x x₀ u
  let μ (u : U) := ∫ z, vectorSignRecordValue z ∂(P u : Measure (VectorSignRecord d))
  let p : ℝ := mass.val / (k : ℝ)
  have hp : 0 ≤ p := div_nonneg mass.property.1 (Nat.cast_nonneg k)
  have hμ (u : U) : μ u =
      (1 - mass.val) • vectorSignRecordValue x₀ + p • ∑ j, vectorSignRecordValue (x j (u j)) :=
    multiTypePopulation_mean hk mass x x₀ u vectorSignRecordValue (measurable_of_finite _)
  unfold vectorSignMinimaxRisk vectorMeanMinimaxRisk approxDPMinimaxRisk
  refine le_iInf fun W => ?_
  let Q (u : U) := iidOutputLaw W.val (P u : Measure (VectorSignRecord d))
  let C := (d : ℝ) * p ^ 2 / 96
  have hC : 0 ≤ C := by unfold C; positivity
  have hsep (u v : U) : 4 * C * (hammingDist u v : ℝ) ≤ ‖μ u - μ v‖ ^ 2 := by
    have hdif : μ u - μ v = p •
        ∑ j, (vectorSignRecordValue (x j (u j)) - vectorSignRecordValue (x j (v j))) := by
      rw [hμ, hμ, add_sub_add_left_eq_sub, ← smul_sub, Finset.sum_sub_distrib]
    rw [hdif, norm_smul, Real.norm_eq_abs, abs_of_nonneg hp, mul_pow]
    have hX := mul_le_mul_of_nonneg_left (hx u v) (sq_nonneg p)
    unfold C
    nlinarith
  have hSuccess (decode : E d → U) (hDecode : Measurable decode) (j : Fin k) :
      (∑ u : U, (Q u).real {z | decode z j = u j}) / (Fintype.card U : ℝ) ≤ 1 - (1 / 2 : ℝ) := by
    have h := multiTypePopulation_private_uniform_recovery hk W.val W.property hε hδ
      mass x x₀ decode hDecode j
    simp only [Fintype.card_fin] at h
    exact h.trans (by linarith)
  obtain ⟨u, hR⟩ := exists_metricSquaredLoss_lower_of_uniform_recovery μ Q hC hsep hSuccess
  have hr : C * (k : ℝ) * (1 / 2) = (d : ℝ) * mass.val ^ 2 / (192 * (k : ℝ)) := by
    dsimp [C, p]
    have hk' : (k : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  rw [hr] at hR
  rw [← mechanismRisk_iidOutputLaw _ _ _ (measurable_metricSquaredLoss _)] at hR
  apply hR.trans
  have hj := le_worstCaseQuadraticRisk
    (fun P : ProbabilityMeasure (VectorSignRecord d) => (P : Measure (VectorSignRecord d)))
    (fun P => ∫ a, vectorSignRecordValue a ∂(P : Measure (VectorSignRecord d)))
    W.val (ContinuousLinearMap.id ℝ (E d)) Set.univ (P u) (Set.mem_univ _)
  unfold iidQuadraticRisk quadraticRisk at hj
  have hl : metricSquaredLoss (μ u) =
      quadraticLoss (ContinuousLinearMap.id ℝ (E d)) (μ u) := by
    funext z
    rw [metricSquaredLoss, dist_eq_norm, quadraticLoss]
    simp
  rw [hl]
  exact hj

end FormalDP
