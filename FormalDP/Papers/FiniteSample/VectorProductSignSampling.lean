import FormalDP.Papers.FiniteSample.VectorScorePrior
import FormalDP.Papers.FiniteSample.VectorMultiTypeRisk
import FormalDP.Statistics.Experiments.BernoulliComparison

/-! Independent-coordinate product populations for the sampling lower bound. -/

noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace FormalDP

private theorem sampleColumnsLaw {d n : ℕ} (t : Fin d → ℝ) (ht : ∀ j, |t j| ≤ 1) :
    (iidLaw (vectorScoreRowLaw t) n).map
        (fun (S : Dataset (VectorSignRecord d) n) (j : Fin d) (i : Fin n) => S i j) =
      Measure.pi (fun j : Fin d => iidLaw (bernoulliSignLaw (t j) (ht j)) n) := by
  rw [show (iidLaw (vectorScoreRowLaw t) n).map
      (fun (S : Dataset (VectorSignRecord d) n) (j : Fin d) (i : Fin n) => S i j) =
        vectorScoreColumnsKernel d n t from vectorScoreRowsKernel_map_columns d n t]
  change (Measure.pi fun j : Fin d => iidLaw (bernoulliSignLaw (max (-1) (min 1 (t j))) _) n) = _
  apply congrArg Measure.pi
  funext j
  have he : max (-1) (min 1 (t j)) = t j := by
    rw [min_eq_right (abs_le.mp (ht j)).2, max_eq_right (abs_le.mp (ht j)).1]
  apply congrArg (fun p => iidLaw (bernoulliMeasure true false p) n)
  apply Subtype.ext
  change (1 + max (-1) (min 1 (t j))) / 2 = (1 + t j) / 2
  rw [he]

private theorem vectorProductSignSamplingOutputTV {d n : ℕ}
    (M : Mechanism (VectorSignRecord d) (E d) n)
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) (u : Fin d → ℝ)
    (hu : ∀ j, |u j| ≤ 1) (j : Fin d) :
    probabilityTV (iidOutputLaw M (vectorScoreRowLaw (Function.update u j t)))
      (iidOutputLaw M (vectorScoreRowLaw (Function.update u j (-t)))) ≤
      ENNReal.ofReal (Real.sqrt (n : ℝ) * (2 * t)) := by
  classical
  let ν := fun k : Fin d => iidLaw (bernoulliSignLaw (u k) (hu k)) n
  let P := iidLaw (bernoulliSignLaw t (by rw [abs_of_nonneg ht]; linarith)) n
  let Q := iidLaw (bernoulliSignLaw (-t) (by rw [abs_neg, abs_of_nonneg ht]; linarith)) n
  let tr (S : Dataset (VectorSignRecord d) n) (k : Fin d) (i : Fin n) := S i k
  let rt (S : Fin d → Dataset Bool n) (i : Fin n) (k : Fin d) := S k i
  let F (z : (Fin d → Dataset Bool n) × Dataset Bool n) :=
    rt (Function.update z.1 j z.2)
  have hF : Measurable F := measurable_of_finite _
  have hsource (v : ℝ) (hv : |v| ≤ 1) :
      ((Measure.pi ν).prod (iidLaw (bernoulliSignLaw v hv) n)).map F =
        iidLaw (vectorScoreRowLaw (Function.update u j v)) n := by
    have hu' (k : Fin d) : |Function.update u j v k| ≤ 1 := by
      by_cases h : k = j
      · subst k
        simpa using hv
      · simpa [Function.update_of_ne h] using hu k
    have hν : Function.update ν j (iidLaw (bernoulliSignLaw v hv) n) =
        (fun k => iidLaw (bernoulliSignLaw (Function.update u j v k) (hu' k)) n) := by
      funext k
      by_cases h : k = j
      · subst k
        simp [Function.update_self]
      · simp [Function.update_of_ne h, ν]
    rw [show F = rt ∘ (fun z => Function.update z.1 j z.2) from rfl,
      ← Measure.map_map (measurable_of_finite _) (measurable_of_finite _),
      pi_update_replace ν _ j, hν, ← sampleColumnsLaw _ hu',
      Measure.map_map (measurable_of_finite _) (measurable_of_finite _)]
    exact Measure.map_id
  have hP := hsource t (by rw [abs_of_nonneg ht]; linarith)
  have hQ := hsource (-t) (by rw [abs_neg, abs_of_nonneg ht]; linarith)
  letI : IsProbabilityMeasure (Measure.map F ((Measure.pi ν).prod P)) :=
    (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr inferInstance
  letI : IsProbabilityMeasure (Measure.map F ((Measure.pi ν).prod Q)) :=
    (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr inferInstance
  have hmap := probabilityTV_map_le ((Measure.pi ν).prod P) ((Measure.pi ν).prod Q) F hF
  have hb := probabilityTV_bind_le
    (iidLaw (vectorScoreRowLaw (Function.update u j t)) n)
    (iidLaw (vectorScoreRowLaw (Function.update u j (-t))) n) M.kernel
  exact hb.trans ((probabilityTV_congr_measure hP.symm hQ.symm).le.trans
    (hmap.trans ((probabilityTV_prod_right_le (Measure.pi ν) P Q).trans
      (bernoulliSignLaw_iidTV_le t ht ht' n))))

/-- For any release of the iid sign database, an independent-coordinate law
already gives the sampling lower bound for empirical-mean releases. -/
theorem vectorSignProductSampling_lower {d n : ℕ} (hn : 0 < n)
    (M : Mechanism (VectorSignRecord d) (E d) n) :
    ∃ θ : Fin d → ℝ, (∀ j, |θ j| ≤ 1 / 2) ∧
      ENNReal.ofReal ((d : ℝ) / (64 * n)) ≤
        mechanismRisk M (iidLaw (vectorScoreRowLaw θ) n)
          (metricSquaredLoss (∫ x, vectorSignRecordValue x ∂vectorScoreRowLaw θ)) := by
  classical
  let s : ℝ := Real.sqrt (n : ℝ)
  let t : ℝ := 1 / (4 * s)
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hns : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hs : (1 : ℝ) ≤ s := Real.one_le_sqrt.mpr hns
  have hs' : 0 < s := zero_lt_one.trans_le hs
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht' : t ≤ 1 / 2 := by
    apply (div_le_iff₀ (show 0 < 4 * s by positivity)).2
    linarith
  let θ (u : VectorSignRecord d) (j : Fin d) := if u j then t else -t
  have hθ (u : VectorSignRecord d) (j : Fin d) : |θ u j| ≤ 1 / 2 := by
    cases h : u j <;> simpa [θ, h, abs_of_nonneg ht] using ht'
  let μ (u : VectorSignRecord d) : E d := WithLp.toLp 2 (θ u)
  let Q (u : VectorSignRecord d) : Measure (E d) := iidOutputLaw M (vectorScoreRowLaw (θ u))
  have hsep (u v : VectorSignRecord d) :
      4 * t ^ 2 * (hammingDist u v : ℝ) ≤ ‖μ u - μ v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hterm (j : Fin d) : ((μ u - μ v) j) ^ 2 =
        if u j ≠ v j then 4 * t ^ 2 else 0 := by
      change (θ u j - θ v j) ^ 2 = _
      cases hu : u j <;> cases hv : v j <;> simp [θ, hu, hv] <;> ring
    simp_rw [hterm, ← Finset.sum_filter]
    simp [hammingDist, nsmul_eq_mul, mul_comm]
  have hsuccess (decode : E d → VectorSignRecord d) (hdecode : Measurable decode) (j : Fin d) :
      (∑ u, (Q u).real {z | decode z j = u j}) /
        (Fintype.card (Fin d → Bool) : ℝ) ≤ 1 - (1 / 4 : ℝ) := by
    apply uniform_finite_tuple_average_le j
    intro u
    simp only [Fintype.sum_bool, Fintype.card_bool, Nat.cast_ofNat, Function.update_self]
    let A : Set (E d) := {z | decode z j = true}
    let B : Set (E d) := {z | decode z j = false}
    have hA : MeasurableSet A :=
      (((measurable_pi_apply j).comp hdecode) (measurableSet_singleton true))
    have hB : Aᶜ = B := by
      ext z
      change (¬decode z j = true) ↔ decode z j = false
      cases decode z j <;> simp
    have hup (a : Bool) : θ (Function.update u j a) =
        Function.update (θ u) j (if a then t else -t) := by
      funext k
      by_cases h : k = j
      · subst k
        simp [θ]
      · simp [θ, Function.update_of_ne h]
    have htv := vectorProductSignSamplingOutputTV M t ht ht' (θ u)
      (fun k => (hθ u k).trans (by norm_num)) j
    have he : Real.sqrt (n : ℝ) * (2 * t) = 1 / 2 := by
      change s * (2 * (1 / (4 * s))) = _
      field_simp
      ring
    rw [he] at htv
    let P₁ := Q (Function.update u j true)
    let P₀ := Q (Function.update u j false)
    have htvo : probabilityTV P₁ P₀ ≤ ENNReal.ofReal (1 / 2) := by
      have e₁ : P₁ = iidOutputLaw M (vectorScoreRowLaw (Function.update (θ u) j t)) := by
        dsimp only [P₁, Q]
        simp [hup]
      have e₀ : P₀ = iidOutputLaw M (vectorScoreRowLaw (Function.update (θ u) j (-t))) := by
        dsimp only [P₀, Q]
        simp [hup]
      rw [probabilityTV_congr_measure e₁ e₀]
      exact htv
    have habs : |P₁.real A - P₀.real A| ≤ 1 / 2 :=
      (ENNReal.ofReal_le_ofReal_iff (by norm_num)).1
        ((probabilityTV_event_le P₁ P₀ A hA).trans htvo)
    have hcomp := measureReal_add_measureReal_compl (μ := P₀) hA
    rw [hB, probReal_univ] at hcomp
    change (P₁.real A + P₀.real B) / 2 ≤ 1 - 1 / 4
    linarith [(abs_le.mp habs).2]
  obtain ⟨u, h⟩ := exists_metricSquaredLoss_lower_of_uniform_recovery μ Q
    (sq_nonneg t) hsep hsuccess
  refine ⟨θ u, hθ u, ?_⟩
  have hrate : t ^ 2 * (d : ℝ) * (1 / 4) = (d : ℝ) / (64 * n) := by
    have hs2 : s ^ 2 = n := Real.sq_sqrt hnR.le
    change (1 / (4 * s)) ^ 2 * (d : ℝ) * (1 / 4) = _
    rw [div_pow, mul_pow, hs2]
    field_simp
    ring
  rw [hrate] at h
  rw [vectorScoreRowLaw_mean _ (fun k => (hθ u k).trans (by norm_num))]
  exact (mechanismRisk_iidOutputLaw M _ _ (measurable_metricSquaredLoss _)).symm.le.trans' h

end FormalDP
