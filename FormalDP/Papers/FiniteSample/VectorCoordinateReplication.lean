import FormalDP.Papers.FiniteSample.VectorMean
import Mathlib.Logic.Equiv.Fin.Basic

noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace FormalDP

private def blockAverage {d s k : ℕ} (e : Fin s × Fin k ↪ Fin d) : E d →L[ℝ] E s :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin s => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j : Fin s =>
      (k : ℝ)⁻¹ • ∑ a : Fin k, EuclideanSpace.proj (𝕜 := ℝ) (e (j, a)))

private theorem blockAverage_apply {d s k : ℕ} (e : Fin s × Fin k ↪ Fin d)
    (z : E d) (j : Fin s) : blockAverage e z j = (k : ℝ)⁻¹ * ∑ a : Fin k, z (e (j,a)) := by
  simp [blockAverage]

private theorem blockAverage_sq_le {d s k : ℕ} (e : Fin s × Fin k ↪ Fin d)
    (hk : 0 < k) (z : E d) : (k : ℝ) * ‖blockAverage e z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  calc
    _ ≤ ∑ j : Fin s, ∑ a : Fin k, ‖z (e (j,a))‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      simp only [blockAverage_apply, Real.norm_eq_abs, sq_abs]
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun _ : Fin k => (1 : ℝ)) (fun a => z (e (j,a)))
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at h
      rw [mul_pow, inv_pow]
      have he : (k : ℝ) * (((k : ℝ)^2)⁻¹ * (∑ a : Fin k, z (e (j,a)))^2) =
          (∑ a : Fin k, z (e (j,a)))^2 / (k : ℝ) := by field_simp
      rw [he]
      exact (div_le_iff₀ hkR).2 (h.trans_eq (mul_comm _ _))
    _ = ∑ p : Fin s × Fin k, ‖z (e p)‖ ^ 2 := by
      rw [Fintype.sum_prod_type]
    _ = ∑ i ∈ Finset.univ.map e, ‖z i‖ ^ 2 := by rw [Finset.sum_map]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => sq_nonneg _)

private def repeatSignCoordinates {d s k : ℕ} (e : Fin s × Fin k ↪ Fin d)
    (x : VectorSignRecord s) : VectorSignRecord d := fun i =>
  if h : i ∈ Set.range e then x (Classical.choose h).1 else false

private theorem repeatSignCoordinates_apply {d s k : ℕ} (e : Fin s × Fin k ↪ Fin d)
    (x : VectorSignRecord s) (j : Fin s) (a : Fin k) :
    repeatSignCoordinates e x (e (j,a)) = x j := by
  unfold repeatSignCoordinates
  rw [dif_pos (Set.mem_range_self (j,a))]
  rw [e.injective (Classical.choose_spec (Set.mem_range_self (f := e) (j,a)))]

private theorem blockAverage_repeatSignCoordinates {d s k : ℕ} (e : Fin s × Fin k ↪ Fin d)
    (hk : 0 < k) (x : VectorSignRecord s) :
    blockAverage e (vectorSignRecordValue (repeatSignCoordinates e x)) = vectorSignRecordValue x := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  ext j
  change blockAverage e (vectorSignRecordValue (repeatSignCoordinates e x)) j = vectorSignRecordValue x j
  rw [blockAverage_apply]
  simp only [vectorSignRecordValue_apply, repeatSignCoordinates_apply, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hkR.ne', one_mul]

/-- Repeating each sign coordinate k times transfers its minimax squared
error with the exact factor k. Padding coordinates carry a constant sign
and the readout averages the repeated coordinates in each block. -/
theorem vectorSignMinimaxRisk_repeated_coordinates (d s k n : ℕ)
    (hk : 0 < k) (hSize : s * k ≤ d) {ε δ : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    (k : ℝ≥0∞) * vectorSignMinimaxRisk s n ε δ ≤ vectorSignMinimaxRisk d n ε δ := by
  let e : Fin s × Fin k ↪ Fin d := finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb hSize)
  let u := repeatSignCoordinates e
  let hu : Measurable u := measurable_of_finite u
  let F := blockAverage e
  let Pembed (P : ProbabilityMeasure (VectorSignRecord s)) := P.map hu.aemeasurable
  have hmap (P : ProbabilityMeasure (VectorSignRecord s)) :
      (P : Measure (VectorSignRecord s)).map u = (Pembed P : Measure (VectorSignRecord d)) := rfl
  have hTarget (P : ProbabilityMeasure (VectorSignRecord s)) :
      F (∫ y, vectorSignRecordValue y ∂(Pembed P : Measure (VectorSignRecord d))) =
        ∫ x, vectorSignRecordValue x ∂(P : Measure (VectorSignRecord s)) := by
    rw [← hmap, integral_map hu.aemeasurable (measurable_of_finite _).aestronglyMeasurable,
      ← ContinuousLinearMap.integral_comp_comm F Integrable.of_finite]
    simp only [F, u, blockAverage_repeatSignCoordinates e hk]
  unfold vectorSignMinimaxRisk vectorMeanMinimaxRisk
  apply approxDPMinimaxRisk_embedding_le (e := Pembed) (f := u) (hf := hu) (hlaw := hmap)
    (F := F) (hF := F.continuous.measurable) (hset := fun _ _ => Set.mem_univ _) (hε := hε) (hδ := hδ)
  intro P _ z
  simp only [quadraticLoss, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
  rw [← hTarget P, ← map_sub,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg k)]
  exact ENNReal.ofReal_le_ofReal (blockAverage_sq_le e hk _)

/-- A lower bound proportional to a smaller dimension holds at every larger
dimension with at most the factor of two lost to incomplete blocks. -/
theorem vectorSignMinimaxRisk_proportional_lower_of_le_dimension (d s n : ℕ)
    (hs : 0 < s) (hsd : s ≤ d) {ε δ r : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hr : 0 ≤ r) (hR : ENNReal.ofReal ((s : ℝ) * r) ≤ vectorSignMinimaxRisk s n ε δ) :
    ENNReal.ofReal ((d : ℝ) * r / 2) ≤ vectorSignMinimaxRisk d n ε δ := by
  let k := d / s
  have hk : 0 < k := Nat.div_pos hsd hs
  have hsk : s * k ≤ d := Nat.mul_div_le d s
  have hdim : (d : ℝ) / 2 ≤ (k : ℝ) * (s : ℝ) := by
    have hRem := Nat.mod_lt d hs
    have hsum : d % s + s * k = d := Nat.mod_add_div d s
    have hS : s ≤ s * k := Nat.le_mul_of_pos_right s hk
    have h : d ≤ 2 * (s * k) := by omega
    have h' : (d : ℝ) ≤ 2 * ((s : ℝ) * (k : ℝ)) := by exact_mod_cast h
    nlinarith
  calc
    _ ≤ ENNReal.ofReal ((k : ℝ) * ((s : ℝ) * r)) := by
      apply ENNReal.ofReal_le_ofReal
      nlinarith only [mul_le_mul_of_nonneg_right hdim hr]
    _ = (k : ℝ≥0∞) * ENNReal.ofReal ((s : ℝ) * r) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast]
    _ ≤ (k : ℝ≥0∞) * vectorSignMinimaxRisk s n ε δ := mul_le_mul_right hR _
    _ ≤ _ := vectorSignMinimaxRisk_repeated_coordinates d s k n hk hsk hε hδ

end FormalDP
