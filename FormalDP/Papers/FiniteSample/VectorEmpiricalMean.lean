import FormalDP.Papers.FiniteSample.VectorUpper
import FormalDP.Papers.FiniteSample.VectorScorePrior
import FormalDP.Privacy.ApproximateDPGroup
import FormalDP.Statistics.Models.BinomialCoupling

/-! The count experiment for releases that depend on the sample
only through the empirical mean. -/

noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace FormalDP

/-- The column counts of a sign-cube database. -/
def vectorSignColumnCounts {d n : ℕ} (S : Dataset (VectorSignRecord d) n) :
    Fin d → Fin (n + 1) :=
  fun j => bernoulliPositiveCount (fun i => S i j)

/-- The empirical sign mean recovered from its column counts.
At sample size zero the formula is totalized to zero. -/
def vectorSignMeanOfCounts {d n : ℕ} (c : Fin d → Fin (n + 1)) : E d :=
  WithLp.toLp 2 (fun j => (n : ℝ)⁻¹ * (2 * ((c j).val : ℝ) - (n : ℝ)))

/-- The empirical mean of a sign database is the affine readout of its column counts. -/
theorem vectorSignMean_eq_of_columnCounts {d n : ℕ} (S : Dataset (VectorSignRecord d) n) :
    boundedVectorMean vectorSignRecordValue n S =
      vectorSignMeanOfCounts (vectorSignColumnCounts S) := by
  classical
  apply PiLp.ext
  intro j
  have hproj := map_sum (EuclideanSpace.proj (𝕜 := ℝ) j)
    (fun i => vectorSignRecordValue (S i)) Finset.univ
  have hs : (∑ i : Fin n, if S i j = true then (1 : ℝ) else 0) =
      ((vectorSignColumnCounts S j).val : ℝ) := by
    simp [vectorSignColumnCounts, bernoulliPositiveCount]
  change ((n : ℝ)⁻¹ • ∑ i, vectorSignRecordValue (S i)) j =
    (n : ℝ)⁻¹ * (2 * ((vectorSignColumnCounts S j).val : ℝ) - (n : ℝ))
  rw [PiLp.smul_apply, smul_eq_mul]
  congr 1
  change (∑ i, vectorSignRecordValue (S i)) j = _
  rw [show (∑ i, vectorSignRecordValue (S i)) j =
    ∑ i, vectorSignRecordValue (S i) j from hproj]
  have hb (i : Fin n) : vectorSignRecordValue (S i) j =
      2 * (if S i j = true then (1 : ℝ) else 0) - 1 := by
    cases h : S i j <;> norm_num [vectorSignRecordValue, h]
  simp_rw [hb, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hs]

private theorem bernoulliPositiveCount_cons_cutoff {m b : ℕ} (hb : b ≤ m) (x : Bool) :
    (bernoulliPositiveCount (Fin.cons x (fun i : Fin m => decide (i.val < b)))).val =
      (if x then 1 else 0) + b := by
  change (Finset.univ.filter fun i : Fin (m + 1) => Fin.cons (α := fun _ => Bool) x (fun i : Fin m => decide (i.val < b)) i = true).card = _
  rw [Fin.card_filter_univ_succ']
  simp [Fin.card_filter_val_lt, min_eq_right hb]

/-- All coordinatewise one-step moves in column counts can occur in one
record replacement, including the unchanged case. -/
theorem exists_vectorSignColumnCounts_oneChange {d n : ℕ} (hn : 0 < n)
    (c c' : Fin d → Fin (n + 1))
    (h : ∀ j, (c j).val ≤ (c' j).val + 1 ∧ (c' j).val ≤ (c j).val + 1) :
    ∃ S T : Dataset (VectorSignRecord d) n,
      vectorSignColumnCounts S = c ∧ vectorSignColumnCounts T = c' ∧ AtMostOneChange S T := by
  cases n with
  | zero => omega
  | succ m =>
    let b (j : Fin d) := min m (min (c j).val (c' j).val)
    let back : Dataset (VectorSignRecord d) m := fun i j => decide (i.val < b j)
    let S : Dataset (VectorSignRecord d) (m + 1) :=
      Fin.cons (fun j => decide (b j < (c j).val)) back
    let T : Dataset (VectorSignRecord d) (m + 1) :=
      Fin.cons (fun j => decide (b j < (c' j).val)) back
    refine ⟨S, T, ?_, ?_, ?_⟩
    · funext j
      have hb : b j ≤ m := min_le_left _ _
      have hc : b j ≤ (c j).val ∧ (c j).val ≤ b j + 1 := by
        have := (c j).isLt
        have := (h j).1
        dsimp only [b]
        omega
      apply Fin.ext
      have he : (fun i => S i j) =
          Fin.cons (decide (b j < (c j).val)) (fun i : Fin m => decide (i.val < b j)) := by
        funext i
        refine Fin.cases ?_ (fun i => ?_) i <;> simp [S, back]
      rw [vectorSignColumnCounts, he, bernoulliPositiveCount_cons_cutoff hb]
      simp only [decide_eq_true_eq]
      split_ifs <;> omega
    · funext j
      have hb : b j ≤ m := min_le_left _ _
      have hc : b j ≤ (c' j).val ∧ (c' j).val ≤ b j + 1 := by
        have := (c' j).isLt
        have := (h j).2
        dsimp only [b]
        omega
      apply Fin.ext
      have he : (fun i => T i j) =
          Fin.cons (decide (b j < (c' j).val)) (fun i : Fin m => decide (i.val < b j)) := by
        funext i
        refine Fin.cases ?_ (fun i => ?_) i <;> simp [T, back]
      rw [vectorSignColumnCounts, he, bernoulliPositiveCount_cons_cutoff hb]
      simp only [decide_eq_true_eq]
      split_ifs <;> omega
    · intro i j hi hj
      have hc (i : Fin (m + 1)) (hi : S i ≠ T i) : i = 0 := by
        revert hi
        refine Fin.cases (by simp) (fun k => ?_) i
        simp [S, T]
      exact (hc i hi).trans (hc j hj).symm

variable {Y : Type*} [MeasurableSpace Y] {d n : ℕ}

/-- An arbitrary kernel reading the empirical mean induces a count channel
with the same privacy budget for every coordinatewise one-step move. -/
theorem vectorSignMeanChannel_countPrivacy (hn : 0 < n)
    (M : Mechanism (VectorSignRecord d) Y n) (K : Kernel (E d) Y)
    (hK : ∀ S, M.kernel S = K (boundedVectorMean vectorSignRecordValue n S))
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hM : IsApproxDP M ε δ)
    (c c' : Fin d → Fin (n + 1))
    (h : ∀ j, (c j).val ≤ (c' j).val + 1 ∧ (c' j).val ≤ (c j).val + 1)
    (A : Set Y) (hA : MeasurableSet A) :
    K (vectorSignMeanOfCounts c) A ≤
      approxDPFactor ε * K (vectorSignMeanOfCounts c') A + approxDPDefect δ := by
  obtain ⟨S, T, hS, hT, hST⟩ := exists_vectorSignColumnCounts_oneChange hn c c' h
  have hpriv := (isApproxDP_iff_atMostOneChange M hε hδ).mp hM S T hST A hA
  rwa [hK S, hK T, vectorSignMean_eq_of_columnCounts, vectorSignMean_eq_of_columnCounts,
    hS, hT] at hpriv

/-- For iid product sign populations, the count law is exactly the
independent product of the binomial column-count laws. -/
theorem vectorSignColumnCounts_productLaw (t : Fin d → ℝ) (ht : ∀ j, |t j| ≤ 1) :
    (iidLaw (vectorScoreRowLaw t) n).map vectorSignColumnCounts =
      Measure.pi (fun j : Fin d =>
        (bernoulliSampleLaw n (bernoulliSignParameter (t j) (ht j))).map bernoulliPositiveCount) := by
  let tr (S : Dataset (VectorSignRecord d) n) (j : Fin d) (i : Fin n) := S i j
  let g (C : Fin d → Dataset Bool n) (j : Fin d) := bernoulliPositiveCount (C j)
  have hcol : vectorScoreColumnsKernel d n t =
      Measure.pi (fun j : Fin d => bernoulliSampleLaw n (bernoulliSignParameter (t j) (ht j))) := by
    change (Measure.pi fun j : Fin d => iidLaw (bernoulliSignLaw (max (-1) (min 1 (t j))) _) n) = _
    apply congrArg Measure.pi
    funext j
    have he : max (-1) (min 1 (t j)) = t j := by
      rw [min_eq_right (abs_le.mp (ht j)).2, max_eq_right (abs_le.mp (ht j)).1]
    apply congrArg (fun p => iidLaw (bernoulliMeasure true false p) n)
    apply Subtype.ext
    change (1 + max (-1) (min 1 (t j))) / 2 = (1 + t j) / 2
    rw [he]
  change (iidLaw (vectorScoreRowLaw t) n).map (g ∘ tr) = _
  rw [← Measure.map_map (measurable_of_finite g) (measurable_of_finite tr)]
  rw [show (iidLaw (vectorScoreRowLaw t) n).map tr = vectorScoreColumnsKernel d n t from
    vectorScoreRowsKernel_map_columns d n t, hcol]
  letI (j : Fin d) : IsProbabilityMeasure
      ((bernoulliSampleLaw n (bernoulliSignParameter (t j) (ht j))).map bernoulliPositiveCount) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).mpr inferInstance
  exact Measure.pi_map_pi (fun _ => (measurable_of_finite _).aemeasurable)

/-- The private output law at a product sign population for the original
record mechanism. -/
def vectorSignProductReleaseLaw (M : Mechanism (VectorSignRecord d) Y n) (t : Fin d → ℝ) :
    Measure Y :=
  M.kernel ∘ₘ iidLaw (vectorScoreRowLaw t) n

private theorem vectorSignProductReleaseLaw_lintegral
    (M : Mechanism (VectorSignRecord d) Y n) (K : Kernel (E d) Y)
    (hK : ∀ S, M.kernel S = K (boundedVectorMean vectorSignRecordValue n S))
    (t : Fin d → ℝ) (A : Set Y) (hA : MeasurableSet A) :
    vectorSignProductReleaseLaw M t A =
      ∫⁻ c, K (vectorSignMeanOfCounts c) A
        ∂((iidLaw (vectorScoreRowLaw t) n).map vectorSignColumnCounts) := by
  unfold vectorSignProductReleaseLaw
  rw [Measure.bind_apply hA (Kernel.aemeasurable _), lintegral_map (measurable_of_finite _)
    (measurable_of_finite vectorSignColumnCounts)]
  simp_rw [hK, vectorSignMean_eq_of_columnCounts]

/-- One record-level privacy comparison between product sign populations
within 1/(8n) in every mean coordinate. The output law is that of the
original empirical-mean release, on the full measurable output space. -/
theorem vectorSignProductReleaseLaw_localPrivacy (hn : 0 < n)
    (M : Mechanism (VectorSignRecord d) Y n) (K : Kernel (E d) Y)
    (hK : ∀ S, M.kernel S = K (boundedVectorMean vectorSignRecordValue n S))
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hM : IsApproxDP M ε δ)
    (t u : Fin d → ℝ)
    (ht : ∀ j, |t j| ≤ 1 / 2) (hu : ∀ j, |u j| ≤ 1 / 2)
    (htu : ∀ j, (n : ℝ) * |t j - u j| ≤ 1 / 8)
    (A : Set Y) (hA : MeasurableSet A) :
    vectorSignProductReleaseLaw M t A ≤
      approxDPFactor ε * vectorSignProductReleaseLaw M u A + approxDPDefect δ := by
  have ht₁ (j) : |t j| ≤ 1 := (ht j).trans (by norm_num)
  have hu₁ (j) : |u j| ≤ 1 := (hu j).trans (by norm_num)
  let p (j) := bernoulliSignParameter (t j) (ht₁ j)
  let q (j) := bernoulliSignParameter (u j) (hu₁ j)
  have hin {v : ℝ} (hv : |v| ≤ 1 / 2) (hv₁ : |v| ≤ 1) :
      (bernoulliSignParameter v hv₁ : ℝ) ∈ Icc (1 / 4) (3 / 4) := by
    have h := abs_le.mp hv
    change (1 / 4 ≤ (1 + v) / 2) ∧ ((1 + v) / 2 ≤ 3 / 4)
    constructor <;> linarith
  have hwidth (j : Fin d) : (n : ℝ) * |(q j : ℝ) - p j| ≤ 1 / 16 := by
    change _ * |(1 + u j) / 2 - (1 + t j) / 2| ≤ _
    rw [show (1 + u j) / 2 - (1 + t j) / 2 = (u j - t j) / 2 by ring,
      abs_div, abs_sub_comm (u j), abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
    linarith [htu j]
  choose γ hγ hfst hsnd hae using fun j =>
    exists_binomialCount_neighbor_coupling n (p j) (q j) (hin (ht j) (ht₁ j))
      (hin (hu j) (hu₁ j)) (hwidth j)
  let Γ := Measure.pi γ
  let f (z : Fin d → Fin (n + 1) × Fin (n + 1)) (j : Fin d) := (z j).1
  let g (z : Fin d → Fin (n + 1) × Fin (n + 1)) (j : Fin d) := (z j).2
  have hmapf : Γ.map f = (iidLaw (vectorScoreRowLaw t) n).map vectorSignColumnCounts := by
    rw [vectorSignColumnCounts_productLaw t ht₁]
    unfold Γ f
    rw [Measure.pi_map_pi (fun j => measurable_fst.aemeasurable)]
    simp_rw [hfst]
    rfl
  have hmapg : Γ.map g = (iidLaw (vectorScoreRowLaw u) n).map vectorSignColumnCounts := by
    rw [vectorSignColumnCounts_productLaw u hu₁]
    unfold Γ g
    rw [Measure.pi_map_pi (fun j => measurable_snd.aemeasurable)]
    simp_rw [hsnd]
    rfl
  have hΓ : ∀ᵐ z ∂Γ, ∀ j, (f z j).val ≤ (g z j).val + 1 ∧
      (g z j).val ≤ (f z j).val + 1 := by
    apply ae_all_iff.2
    intro j
    exact (measurePreserving_eval γ j).quasiMeasurePreserving.ae (hae j)
  rw [vectorSignProductReleaseLaw_lintegral M K hK t A hA,
    vectorSignProductReleaseLaw_lintegral M K hK u A hA, ← hmapf, ← hmapg,
    lintegral_map (measurable_of_finite _) (measurable_of_finite f),
    lintegral_map (measurable_of_finite _) (measurable_of_finite g)]
  have hl := lintegral_mono_ae (μ := Γ) (hΓ.mono fun z hz =>
    vectorSignMeanChannel_countPrivacy hn M K hK hε hδ hM (f z) (g z) hz A hA)
  have hm : Measurable (fun z => K (vectorSignMeanOfCounts (g z)) A) := measurable_of_finite _
  rw [lintegral_add_left (measurable_const.fun_mul hm), lintegral_const_mul _ hm,
    lintegral_const, measure_univ, mul_one] at hl
  exact hl

/-- The empirical-mean output laws satisfy the ordinary group bound when
the segment between their means is divided into sufficiently short steps. -/
theorem vectorSignProductReleaseLaw_groupPrivacy (hn : 0 < n)
    (M : Mechanism (VectorSignRecord d) Y n) (K : Kernel (E d) Y)
    (hK : ∀ S, M.kernel S = K (boundedVectorMean vectorSignRecordValue n S))
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hM : IsApproxDP M ε δ)
    (r : ℕ) (t u : Fin d → ℝ)
    (ht : ∀ j, |t j| ≤ 1 / 2) (hu : ∀ j, |u j| ≤ 1 / 2)
    (htu : ∀ j, (n : ℝ) * |t j - u j| ≤ (r : ℝ) / 8)
    (A : Set Y) (hA : MeasurableSet A) :
    vectorSignProductReleaseLaw M t A ≤
      approxDPFactor ε ^ r * vectorSignProductReleaseLaw M u A +
        approxDPDefect δ * approxDPGeom (approxDPFactor ε) r := by
  induction r generalizing t with
  | zero =>
    have he : t = u := by
      funext j
      have h : (n : ℝ) * |t j - u j| ≤ 0 := by simpa using htu j
      have hz : |t j - u j| ≤ 0 := nonpos_of_mul_nonpos_right h (by exact_mod_cast hn)
      exact sub_eq_zero.mp (abs_eq_zero.mp (hz.antisymm (abs_nonneg _)))
    simp [he]
  | succ r ih =>
    let c : ℝ := (r + 1 : ℝ)⁻¹
    let v (j : Fin d) := (1 - c) * t j + c * u j
    have hc : 0 ≤ c := by positivity
    have hc₁ : c ≤ 1 := by
      dsimp [c]
      exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) r])
    have hv (j : Fin d) : |v j| ≤ 1 / 2 := by
      calc
        _ ≤ |(1 - c) * t j| + |c * u j| := abs_add_le _ _
        _ = (1 - c) * |t j| + c * |u j| := by rw [abs_mul, abs_mul,
          abs_of_nonneg (sub_nonneg.mpr hc₁), abs_of_nonneg hc]
        _ ≤ (1 - c) * (1 / 2) + c * (1 / 2) :=
          add_le_add (mul_le_mul_of_nonneg_left (ht j) (sub_nonneg.mpr hc₁))
            (mul_le_mul_of_nonneg_left (hu j) hc)
        _ = _ := by ring
    have hm (j : Fin d) : (n : ℝ) * |t j - u j| ≤ ((r : ℝ) + 1) / 8 := by simpa using htu j
    have hp : 0 < (r + 1 : ℝ) := by positivity
    have htv (j : Fin d) : (n : ℝ) * |t j - v j| ≤ 1 / 8 := by
      rw [show t j - v j = c * (t j - u j) by dsimp [v]; ring,
        abs_mul, abs_of_nonneg hc]
      calc
        _ = c * ((n : ℝ) * |t j - u j|) := by ring
        _ ≤ c * (((r : ℝ) + 1) / 8) := mul_le_mul_of_nonneg_left (hm j) hc
        _ = _ := by dsimp [c]; field_simp
    have hvu (j : Fin d) : (n : ℝ) * |v j - u j| ≤ (r : ℝ) / 8 := by
      rw [show v j - u j = (1 - c) * (t j - u j) by dsimp [v]; ring,
        abs_mul, abs_of_nonneg (sub_nonneg.mpr hc₁)]
      calc
        _ = (1 - c) * ((n : ℝ) * |t j - u j|) := by ring
        _ ≤ (1 - c) * (((r : ℝ) + 1) / 8) := mul_le_mul_of_nonneg_left (hm j) (by linarith)
        _ = _ := by dsimp [c]; field_simp; ring
    have h₁ := vectorSignProductReleaseLaw_localPrivacy hn M K hK hε hδ hM t v ht hv htv A hA
    have h₂ := ih v hv hvu
    calc
      _ ≤ approxDPFactor ε * vectorSignProductReleaseLaw M v A + approxDPDefect δ := h₁
      _ ≤ approxDPFactor ε *
          (approxDPFactor ε ^ r * vectorSignProductReleaseLaw M u A +
            approxDPDefect δ * approxDPGeom (approxDPFactor ε) r) + approxDPDefect δ :=
        add_le_add (mul_le_mul_right h₂ _) le_rfl
      _ = _ := by simp only [pow_succ, approxDPGeom_succ]; ring

/-- The explicit ceiling of eight times the sample size and the maximal
coordinate shift gives the allowable count of group-privacy steps. -/
theorem vectorSignProductReleaseLaw_groupPrivacy_ceil (hn : 0 < n)
    (M : Mechanism (VectorSignRecord d) Y n) (K : Kernel (E d) Y)
    (hK : ∀ S, M.kernel S = K (boundedVectorMean vectorSignRecordValue n S))
    {ε δ Δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hM : IsApproxDP M ε δ)
    (t u : Fin d → ℝ)
    (ht : ∀ j, |t j| ≤ 1 / 2) (hu : ∀ j, |u j| ≤ 1 / 2)
    (htu : ∀ j, |t j - u j| ≤ Δ)
    (A : Set Y) (hA : MeasurableSet A) :
    let r := ⌈8 * (n : ℝ) * Δ⌉₊
    vectorSignProductReleaseLaw M t A ≤
      approxDPFactor ε ^ r * vectorSignProductReleaseLaw M u A +
        approxDPDefect δ * approxDPGeom (approxDPFactor ε) r := by
  dsimp
  apply vectorSignProductReleaseLaw_groupPrivacy hn M K hK hε hδ hM _ t u ht hu _ A hA
  intro j
  have h := mul_le_mul_of_nonneg_left (htu j) (Nat.cast_nonneg (α := ℝ) n)
  have hr := Nat.le_ceil (8 * (n : ℝ) * Δ)
  linarith

end FormalDP
