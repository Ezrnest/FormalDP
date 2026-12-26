import FormalDP.Privacy.ApproximateDPSymmetrization
import FormalDP.Statistics.Experiments.BernoulliOutput
import FormalDP.Statistics.Models.BinomialHardy
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

/-!
# Fisher information upper bound for private Bernoulli samples

The Bernoulli count kernel exactly preserves the output experiment, and
the two directed privacy defects control the tilted count score.
-/

noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace FormalDP

variable {Y : Type*} [MeasurableSpace Y] {n : ℕ}

private def boolCountRepresentative (k : Fin (n + 1)) : Dataset Bool n :=
  fun i => decide (i.val < k.val)

private theorem boolCountRepresentative_true (k : Fin (n + 1)) :
    datasetCounts (boolCountRepresentative k) true = k.val := by
  unfold datasetCounts
  rw [Fintype.card_subtype]
  simp only [boolCountRepresentative, decide_eq_true_eq]
  rw [Fin.card_filter_val_lt, min_eq_right (by omega)]

private theorem boolCountRepresentative_adjacent (i : Fin n) :
    Adjacent (boolCountRepresentative i.castSucc) (boolCountRepresentative i.succ) := by
  refine ⟨i, ?_, ?_⟩
  · simp [boolCountRepresentative]
  · intro j hj
    have hne : j.val ≠ i.val := fun he => hj (Fin.ext he)
    have he : (j.val < i.val) = (j.val < i.val + 1) := propext (by omega)
    simp [boolCountRepresentative, he]

private theorem boolCountRepresentative_profile (S : Dataset Bool n) :
    datasetCountProfile (boolCountRepresentative
      ⟨datasetCounts S true, Nat.lt_succ_of_le (datasetCounts_le S true)⟩) = datasetCountProfile S := by
  apply Subtype.ext
  have he : datasetCounts (boolCountRepresentative
      ⟨datasetCounts S true, Nat.lt_succ_of_le (datasetCounts_le S true)⟩) true = datasetCounts S true :=
    boolCountRepresentative_true _
  have h₁ := datasetCounts_sum S
  have h₂ := datasetCounts_sum (boolCountRepresentative
      ⟨datasetCounts S true, Nat.lt_succ_of_le (datasetCounts_le S true)⟩)
  simp only [Fintype.sum_bool] at h₁ h₂
  funext b
  change datasetCounts (boolCountRepresentative
    ⟨datasetCounts S true, Nat.lt_succ_of_le (datasetCounts_le S true)⟩) b = datasetCounts S b
  cases b
  · omega
  · exact he

/-- Read the symmetrized output kernel on the Bernoulli count (including
the endpoint counts zero and `n`). -/
def bernoulliCountKernel (M : Mechanism Bool Y n) : Kernel (Fin (n + 1)) Y :=
  (countKernel M).comap (datasetCountProfile ∘ boolCountRepresentative) (measurable_of_finite _)

instance bernoulliCountKernel_isMarkov (M : Mechanism Bool Y n) :
    IsMarkovKernel (bernoulliCountKernel M) := by
  unfold bernoulliCountKernel
  infer_instance

private theorem bernoulliCountKernel_factor_aux (M : Mechanism Bool Y n) (S : Dataset Bool n) :
    bernoulliCountKernel M ⟨datasetCounts S true, Nat.lt_succ_of_le (datasetCounts_le S true)⟩ =
      (symmetrize M).kernel S := by
  rw [bernoulliCountKernel, Kernel.comap_apply, Function.comp_apply,
    boolCountRepresentative_profile, countKernel_factor]

private theorem bernoulliPositiveCount_eq_count (S : Dataset Bool n) :
    (bernoulliPositiveCount S).val = datasetCounts S true := by
  simp only [bernoulliPositiveCount, Fin.val_mk, datasetCounts, Fintype.card_subtype]

theorem bernoulliPositiveCount_surjective (n : ℕ) :
    Function.Surjective (bernoulliPositiveCount (n := n)) := by
  intro k
  refine ⟨boolCountRepresentative k, Fin.ext ?_⟩
  rw [bernoulliPositiveCount_eq_count, boolCountRepresentative_true]

theorem bernoulliCountKernel_factor (M : Mechanism Bool Y n) (S : Dataset Bool n) :
    bernoulliCountKernel M (bernoulliPositiveCount S) = (symmetrize M).kernel S := by
  have he : bernoulliPositiveCount S =
      ⟨datasetCounts S true, Nat.lt_succ_of_le (datasetCounts_le S true)⟩ :=
    Fin.ext (bernoulliPositiveCount_eq_count S)
  rw [he, bernoulliCountKernel_factor_aux]

/-- Count symmetrization preserves the original output law throughout the
Bernoulli family, so its Fisher information is that of the actual release. -/
theorem bernoulliCountKernel_output (M : Mechanism Bool Y n) (p : Icc (0 : ℝ) 1) :
    bernoulliCountKernel M ∘ₘ (bernoulliSampleLaw n p).map bernoulliPositiveCount =
      M.kernel ∘ₘ bernoulliSampleLaw n p := by
  have hmap : Measurable (bernoulliPositiveCount (n := n)) := measurable_of_finite _
  calc
    _ = (symmetrize M).kernel ∘ₘ bernoulliSampleLaw n p := by
      ext A hA
      rw [Measure.bind_apply hA (Kernel.aemeasurable _), Measure.bind_apply hA (Kernel.aemeasurable _),
        lintegral_map ((bernoulliCountKernel M).measurable_coe hA) hmap]
      simp_rw [bernoulliCountKernel_factor]
    _ = _ := symmetrize_bind_iidLaw M _

/-- Both directed record-level privacy inequalities hold on consecutive counts. -/
theorem bernoulliCountKernel_adjacent (M : Mechanism Bool Y n) {ε δ : ℝ}
    (hM : IsApproxDP M ε δ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (i : Fin n) (A : Set Y) (hA : MeasurableSet A) :
    bernoulliCountKernel M i.succ A ≤
        approxDPFactor ε * bernoulliCountKernel M i.castSucc A + approxDPDefect δ ∧
      bernoulliCountKernel M i.castSucc A ≤
        approxDPFactor ε * bernoulliCountKernel M i.succ A + approxDPDefect δ := by
  have hc : CountAdjacent (datasetCountProfile (boolCountRepresentative i.castSucc))
      (datasetCountProfile (boolCountRepresentative i.succ)) :=
    ⟨_, _, boolCountRepresentative_adjacent i, rfl, rfl⟩
  have hcount := isApproxDPKernel_countKernel M hM hε hδ
  simpa only [bernoulliCountKernel, Kernel.comap_apply, Function.comp_apply] using
    And.intro (hcount _ _ hc.symm A hA) (hcount _ _ hc A hA)

private theorem realDensity_defect_integral_le {P Q ν : Measure Y}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] [IsFiniteMeasure ν]
    (hP : P ≪ ν) (hQ : Q ≪ ν) {r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 ≤ δ)
    (h : ∀ A : Set Y, MeasurableSet A → P A ≤ ENNReal.ofReal r * Q A + ENNReal.ofReal δ) :
    (∫ y, max ((P.rnDeriv ν y).toReal - r * (Q.rnDeriv ν y).toReal) 0 ∂ν) ≤ δ := by
  let f : Y → ℝ := fun y => (P.rnDeriv ν y).toReal
  let g : Y → ℝ := fun y => (Q.rnDeriv ν y).toReal
  let A : Set Y := {y | 0 < f y - r * g y}
  have hf : Measurable f := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hg : Measurable g := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hA : MeasurableSet A := measurableSet_lt measurable_const (hf.sub (hg.const_mul r))
  have hEq : (fun y => max (f y - r * g y) 0) = A.indicator (fun y => f y - r * g y) := by
    funext y
    by_cases hy : 0 < f y - r * g y
    · rw [Set.indicator_of_mem (show y ∈ A from hy), max_eq_left hy.le]
    · rw [Set.indicator_of_notMem (show y ∉ A from hy), max_eq_right (le_of_not_gt hy)]
  change (∫ y, max (f y - r * g y) 0 ∂ν) ≤ δ
  rw [hEq, integral_indicator hA]
  have hfi : IntegrableOn f A ν := Measure.integrable_toReal_rnDeriv.integrableOn
  have hgi : IntegrableOn g A ν := Measure.integrable_toReal_rnDeriv.integrableOn
  rw [integral_sub hfi (hgi.const_mul r), integral_const_mul,
    Measure.setIntegral_toReal_rnDeriv' hP hA, Measure.setIntegral_toReal_rnDeriv' hQ hA]
  have hreal := h A hA
  rw [← ofReal_measureReal (μ := P), ← ofReal_measureReal (μ := Q),
    ← ENNReal.ofReal_mul hr,
    ← ENNReal.ofReal_add (mul_nonneg hr measureReal_nonneg) hδ] at hreal
  have hreal' := (ENNReal.ofReal_le_ofReal_iff (add_nonneg (mul_nonneg hr measureReal_nonneg) hδ)).mp hreal
  linarith

local notation "countMass" => bernoulliCountMass

private def countMixture (n : ℕ) (p : ℝ) (f : Fin (n + 1) → ℝ) : ℝ :=
  ∑ k : Fin (n + 1), countMass n p k * f k

private def countCenteredMoment (n : ℕ) (p : ℝ) (f : Fin (n + 1) → ℝ) : ℝ :=
  ∑ k : Fin (n + 1), countMass n p k * ((k : ℝ) - (n : ℝ) * p) * f k

private def countFlux (n : ℕ) (p : ℝ) (i : Fin n) : ℝ :=
  p * ((n : ℝ) - (i : ℝ)) * countMass n p i

private theorem countFlux_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (i : Fin n) :
    0 ≤ countFlux n p i := by
  have hi : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast i.isLt.le
  exact mul_nonneg (mul_nonneg hp0 (sub_nonneg.mpr hi)) (bernoulliCountMass_nonneg n hp0 hp1 i)

private theorem countMixture_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {f : Fin (n + 1) → ℝ} (hf : ∀ k, 0 ≤ f k) : 0 ≤ countMixture n p f :=
  Finset.sum_nonneg fun k _ => mul_nonneg (bernoulliCountMass_nonneg n hp0 hp1 k) (hf k)

private theorem countCenteredMoment_ratio_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {f : Fin (n + 1) → ℝ} (hf : ∀ k, 0 ≤ f k) :
    (countCenteredMoment n p f) ^ 2 / countMixture n p f ≤
      ∑ k : Fin (n + 1), countMass n p k * ((k : ℝ) - (n : ℝ) * p) ^ 2 * f k := by
  let w : Fin (n + 1) → ℝ := fun k => countMass n p k * f k
  let z : Fin (n + 1) → ℝ := fun k => (k : ℝ) - (n : ℝ) * p
  have hw (k : Fin (n + 1)) : 0 ≤ w k := mul_nonneg (bernoulliCountMass_nonneg n hp0 hp1 k) (hf k)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun k => Real.sqrt (w k)) (fun k => Real.sqrt (w k) * z k)
  have h₁ (k : Fin (n + 1)) : Real.sqrt (w k) * (Real.sqrt (w k) * z k) =
      countMass n p k * ((k : ℝ) - (n : ℝ) * p) * f k := by
    have := Real.sq_sqrt (hw k)
    change Real.sqrt (w k) * (Real.sqrt (w k) * z k) = countMass n p k * z k * f k
    dsimp [w] at *
    linear_combination z k * this
  have h₂ (k : Fin (n + 1)) : (Real.sqrt (w k) * z k) ^ 2 =
      countMass n p k * ((k : ℝ) - (n : ℝ) * p) ^ 2 * f k := by
    rw [mul_pow, Real.sq_sqrt (hw k)]
    dsimp [w, z]
    ring
  simp_rw [h₁, h₂, Real.sq_sqrt (hw _)] at hcs
  change (countCenteredMoment n p f) ^ 2 ≤ countMixture n p f * _ at hcs
  rcases (countMixture_nonneg hp0 hp1 hf).eq_or_lt with hq | hq
  · simp only [← hq, div_zero]
    exact Finset.sum_nonneg fun k _ => mul_nonneg
      (mul_nonneg (bernoulliCountMass_nonneg n hp0 hp1 k) (sq_nonneg _)) (hf k)
  · exact (div_le_iff₀ hq).mpr (by simpa [mul_comm] using hcs)

private def tiltNormalizer (p s : ℝ) : ℝ := 1 - p + p * s

private def tiltProbability (p s : ℝ) : ℝ := p * s / tiltNormalizer p s

private theorem tiltNormalizer_pos {p s : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hs : 0 < s) :
    0 < tiltNormalizer p s := add_pos (sub_pos.mpr hp1) (mul_pos hp0 hs)

private theorem tiltProbability_complement {p s : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hs : 0 < s) :
    1 - tiltProbability p s = (1 - p) / tiltNormalizer p s := by
  unfold tiltProbability
  have hD := (tiltNormalizer_pos hp0 hp1 hs).ne'
  field_simp
  simp only [tiltNormalizer]
  ring

private theorem tiltProbability_mem {p s : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hs : 0 < s) :
    0 < tiltProbability p s ∧ tiltProbability p s < 1 := by
  have hD := tiltNormalizer_pos hp0 hp1 hs
  refine ⟨div_pos (mul_pos hp0 hs) hD, ?_⟩
  have hp := div_pos (sub_pos.mpr hp1) hD
  rw [← tiltProbability_complement hp0 hp1 hs] at hp
  linarith

private theorem countMass_tilt {p s : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hs : 0 < s)
    {k : ℕ} (hk : k ≤ n) :
    countMass n (tiltProbability p s) k =
      countMass n p k * s ^ k / tiltNormalizer p s ^ n := by
  unfold bernoulliCountMass
  rw [tiltProbability_complement hp0 hp1 hs, tiltProbability, div_pow, div_pow, mul_pow]
  have hD : tiltNormalizer p s ≠ 0 := (tiltNormalizer_pos hp0 hp1 hs).ne'
  have hpow : tiltNormalizer p s ^ k * tiltNormalizer p s ^ (n - k) = tiltNormalizer p s ^ n := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  rw [← hpow]
  field_simp

private theorem tilt_readout_identities {p s : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hs : 0 < s)
    (f : Fin (n + 1) → ℝ) :
    let D := tiltNormalizer p s
    let p' := tiltProbability p s
    let g : Fin (n + 1) → ℝ := fun k => f k / s ^ k.val
    countMixture n p f = D ^ n * countMixture n p' g ∧
      countCenteredMoment n p f - (n : ℝ) * (p' - p) * countMixture n p f =
        D ^ n * countCenteredMoment n p' g := by
  dsimp only
  let D := tiltNormalizer p s
  let p' := tiltProbability p s
  let g : Fin (n + 1) → ℝ := fun k => f k / s ^ k.val
  have hD : D ≠ 0 := (tiltNormalizer_pos hp0 hp1 hs).ne'
  have hmass (k : Fin (n + 1)) :
      D ^ n * (countMass n p' k * g k) = countMass n p k * f k := by
    dsimp [D, p', g] at *
    rw [countMass_tilt hp0 hp1 hs (Nat.le_of_lt_succ k.isLt)]
    field_simp [hD, hs.ne']
  change countMixture n p f = D ^ n * countMixture n p' g ∧
    countCenteredMoment n p f - (n : ℝ) * (p' - p) * countMixture n p f =
      D ^ n * countCenteredMoment n p' g
  constructor
  · unfold countMixture
    simp_rw [Finset.mul_sum, hmass]
  · unfold countCenteredMoment countMixture
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    calc
      _ = (countMass n p k * f k) * ((k : ℝ) - (n : ℝ) * p') := by ring
      _ = _ := by rw [← hmass]; ring

private theorem tiltNormalizer_lower {p s : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hs : 1 / 2 ≤ s) : 1 / 2 ≤ tiltNormalizer p s := by
  unfold tiltNormalizer
  nlinarith [mul_nonneg hp (sub_nonneg.mpr hs)]

private theorem tiltProbability_shift {p s e : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hs : 1 / 2 ≤ s) (he : |s - 1| ≤ e) : |tiltProbability p s - p| ≤ 2 * e := by
  have hD := tiltNormalizer_lower hp0.le hp1.le hs
  have hDpos : 0 < tiltNormalizer p s := by linarith
  have ha : tiltProbability p s - p = p * (1 - p) * (s - 1) / tiltNormalizer p s := by
    unfold tiltProbability
    field_simp
    unfold tiltNormalizer
    ring
  rw [ha, abs_div, abs_mul, abs_of_nonneg (mul_nonneg hp0.le (sub_nonneg.mpr hp1.le)),
    abs_of_pos hDpos]
  apply (div_le_iff₀ hDpos).mpr
  have he0 := (abs_nonneg _).trans he
  have hp : p * (1 - p) ≤ 1 := by nlinarith [sq_nonneg p]
  calc
    _ ≤ 1 * |s - 1| := mul_le_mul_of_nonneg_right hp (abs_nonneg _)
    _ ≤ e := by simpa using he
    _ ≤ 2 * e * tiltNormalizer p s := by nlinarith [mul_nonneg he0 (sub_nonneg.mpr hD)]

private def countOrientation (forward : Bool) (x : ℝ) : ℝ := if forward then x else -x

private def directedCountJump (forward : Bool) (r : ℝ) (f : Fin (n + 1) → ℝ) (i : Fin n) : ℝ :=
  if forward then f i.succ - r * f i.castSucc else f i.castSucc - r * f i.succ

private def tiltFactor (forward : Bool) (r : ℝ) : ℝ := if forward then r else r⁻¹

private theorem tiltFactor_bounds {r : ℝ} (hr : 1 ≤ r) (hr2 : r ≤ 2) (forward : Bool) :
    1 / 2 ≤ tiltFactor forward r ∧ |tiltFactor forward r - 1| ≤ r - 1 := by
  have hr0 : 0 < r := by linarith
  cases forward
  · have hlow : 1 / 2 ≤ r⁻¹ := by
      rw [inv_eq_one_div]
      exact (le_div_iff₀ hr0).mpr (by linarith)
    have hupper : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr
    have hdiff : 1 - r⁻¹ ≤ r - 1 := by
      rw [inv_eq_one_div]
      have haux := sq_nonneg (r - 1)
      have heq : (1 - 1 / r) * r = r - 1 := by field_simp
      exact (le_of_mul_le_mul_right (by nlinarith : (1 - 1 / r) * r ≤ (r - 1) * r) hr0)
    simpa only [tiltFactor, Bool.false_eq_true, if_false, abs_of_nonpos (sub_nonpos.mpr hupper),
      neg_sub] using And.intro hlow hdiff
  · simpa only [tiltFactor, if_true, abs_of_nonneg (sub_nonneg.mpr hr)] using
      (show 1 / 2 ≤ r ∧ r - 1 ≤ r - 1 from ⟨by linarith, le_rfl⟩)

private theorem tiltedEdge_bound {p r : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hr : 1 ≤ r) (hr2 : r ≤ 2) (forward : Bool) (f : Fin (n + 1) → ℝ) (i : Fin n) :
    let s := tiltFactor forward r
    let D := tiltNormalizer p s
    let p' := tiltProbability p s
    let g : Fin (n + 1) → ℝ := fun k => f k / s ^ k.val
    D ^ n * (countFlux n p' i * (Real.sqrt n + |(i : ℝ) - (n : ℝ) * p'|) *
      max (directedCountJump forward 1 g i) 0) ≤
      2 * (countFlux n p i * (Real.sqrt n + |(i : ℝ) - (n : ℝ) * p| + 2 * n * (r - 1)) *
        max (directedCountJump forward r f i) 0) := by
  dsimp only
  let s := tiltFactor forward r
  let D := tiltNormalizer p s
  let p' := tiltProbability p s
  let g : Fin (n + 1) → ℝ := fun k => f k / s ^ k.val
  let j := if forward then i.val + 1 else i.val
  have hraw := tiltFactor_bounds hr hr2 forward
  have hs : 0 < s := by linarith [hraw.1]
  have hD : 0 < D := tiltNormalizer_pos hp0 hp1 hs
  have hr0 : 0 < r := by linarith
  have hDlow : 1 / 2 ≤ D := tiltNormalizer_lower hp0.le hp1.le hraw.1
  have hweight : Real.sqrt n + |(i : ℝ) - (n : ℝ) * p'| ≤
      Real.sqrt n + |(i : ℝ) - (n : ℝ) * p| + 2 * n * (r - 1) := by
    have hsft := tiltProbability_shift hp0 hp1 hraw.1 hraw.2
    have htri := abs_add_le ((i : ℝ) - (n : ℝ) * p) ((n : ℝ) * (p - p'))
    rw [show (i : ℝ) - n * p' = ((i : ℝ) - n * p) + n * (p - p') by ring]
    rw [abs_mul (↑n : ℝ) (p - p'),
      show |(n : ℝ)| = (n : ℝ) from abs_of_nonneg (Nat.cast_nonneg n), abs_sub_comm p p'] at htri
    nlinarith [mul_le_mul_of_nonneg_left hsft (Nat.cast_nonneg (α := ℝ) n)]
  have hjump : directedCountJump forward 1 g i = directedCountJump forward r f i / s ^ j := by
    cases forward
    · simp only [directedCountJump, Bool.false_eq_true, if_false, g, tiltFactor, j, s,
        Fin.val_castSucc, Fin.val_succ, one_mul, pow_succ, inv_pow]
      field_simp
    · simp only [directedCountJump, if_true, g, tiltFactor, j, s,
        Fin.val_castSucc, Fin.val_succ, one_mul, pow_succ]
      field_simp
  have hflux : D ^ n * countFlux n p' i / s ^ j =
      (if forward then 1 else s) / D * countFlux n p i := by
    unfold countFlux
    rw [countMass_tilt hp0 hp1 hs i.isLt.le]
    change D ^ n * (p' * ((n : ℝ) - (i : ℝ)) * (countMass n p i * s ^ i.val / D ^ n)) / s ^ j = _
    cases forward <;> simp only [j, Bool.false_eq_true, if_false, if_true, pow_succ, p', tiltProbability]
    all_goals
      dsimp [D] at hD ⊢
      field_simp
  have hscale : (if forward then 1 else s) / D ≤ 2 := by
    apply (div_le_iff₀ hD).mpr
    cases forward
    · have hinv : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr
      simp only [Bool.false_eq_true, if_false, s, tiltFactor]
      linarith
    · simp only [if_true]
      linarith
  change D ^ n * (countFlux n p' i * (Real.sqrt n + |(i : ℝ) - (n : ℝ) * p'|) *
    max (directedCountJump forward 1 g i) 0) ≤ _
  rw [hjump, ← zero_div (s ^ j), max_div_div_right (pow_nonneg hs.le _), zero_div]
  rw [show D ^ n * (countFlux n p' i * (Real.sqrt n + |(i : ℝ) - n * p'|) *
      (max (directedCountJump forward r f i) 0 / s ^ j)) =
      (D ^ n * countFlux n p' i / s ^ j) * (Real.sqrt n + |(i : ℝ) - n * p'|) *
        max (directedCountJump forward r f i) 0 by ring, hflux]
  have hmono := mul_le_mul hscale hweight (by positivity : 0 ≤ Real.sqrt n + |(i : ℝ) - n * p'|)
    (by norm_num : (0 : ℝ) ≤ 2)
  have ha := countFlux_nonneg hp0.le hp1.le i
  have hd := le_max_right (directedCountJump forward r f i) 0
  calc
    _ = ((if forward then 1 else s) / D * (Real.sqrt n + |(i : ℝ) - n * p'|)) *
        (countFlux n p i * max (directedCountJump forward r f i) 0) := by ring
    _ ≤ _ := by
      have h' := mul_le_mul_of_nonneg_right hmono (mul_nonneg ha hd)
      nlinarith only [h']

private theorem shifted_positive_part_ratio (b u q m : ℝ) (hq : 0 ≤ q) (hm : 0 ≤ m)
    (hu : |u| ≤ m) :
    (max b 0) ^ 2 / q ≤ 2 * (max (b - u * q) 0) ^ 2 / q + 2 * m ^ 2 * q := by
  by_cases hq' : q = 0
  · simp [hq']
  have hqpos : 0 < q := lt_of_le_of_ne hq (Ne.symm hq')
  have hmono : max b 0 ≤ max (b - u * q) 0 + m * q := by
    apply max_le
    · have h := le_max_left (b - u * q) 0
      linarith [mul_le_mul_of_nonneg_right ((le_abs_self u).trans hu) hq]
    · positivity
  have hs := (sq_le_sq₀ (le_max_right b 0) (by positivity)).mpr hmono
  apply (div_le_iff₀ hqpos).mpr
  calc
    _ ≤ (max (b - u * q) 0 + m * q) ^ 2 := hs
    _ ≤ 2 * max (b - u * q) 0 ^ 2 + 2 * m ^ 2 * q ^ 2 := by
      nlinarith [sq_nonneg (max (b - u * q) 0 - m * q)]
    _ = _ := by field_simp

private theorem scaled_positive_part_ratio (b q R : ℝ) (hR : 0 < R) :
    (max (R * b) 0) ^ 2 / (R * q) = R * ((max b 0) ^ 2 / q) := by
  rw [← mul_zero R, ← mul_max_of_nonneg _ _ hR.le]
  by_cases hq : q = 0
  · simp [hq]
  field_simp
  ring_nf

private theorem directionalHardyBound (forward : Bool) (hn : 0 < n)
    (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (f : Fin (n + 1) → ℝ) (hf : ∀ k, 0 ≤ f k) :
    (max (countOrientation forward (countCenteredMoment n p f)) 0) ^ 2 / countMixture n p f ≤
      12 * ∑ i : Fin n, countFlux n p i * (Real.sqrt n + |(i : ℝ) - (n : ℝ) * p|) *
        max (directedCountJump forward 1 f i) 0 := by
  cases forward
  · simpa only [countOrientation, countCenteredMoment, countMixture, countFlux, directedCountJump,
      Bool.false_eq_true, if_false, one_mul] using binomialHardyCoarea_lower n hn p hp0 hp1 f hf
  · simpa only [countOrientation, countCenteredMoment, countMixture, countFlux, directedCountJump,
      if_true, one_mul] using binomialHardyCoarea_upper n hn p hp0 hp1 f hf

private theorem tiltedScore_oneSide {p r : ℝ} (hn : 0 < n) (hp0 : 0 < p) (hp1 : p < 1)
    (hr : 1 ≤ r) (hr2 : r ≤ 2) (forward : Bool)
    (f : Fin (n + 1) → ℝ) (hf : ∀ k, 0 ≤ f k) :
    (max (countOrientation forward (countCenteredMoment n p f)) 0) ^ 2 / countMixture n p f ≤
      8 * (n : ℝ) ^ 2 * (r - 1) ^ 2 * countMixture n p f +
        48 * ∑ i : Fin n, countFlux n p i *
          (Real.sqrt n + |(i : ℝ) - (n : ℝ) * p| + 2 * n * (r - 1)) *
            max (directedCountJump forward r f i) 0 := by
  let s := tiltFactor forward r
  let D := tiltNormalizer p s
  let p' := tiltProbability p s
  let g : Fin (n + 1) → ℝ := fun k => f k / s ^ k.val
  have hraw := tiltFactor_bounds hr hr2 forward
  have hs : 0 < s := by linarith [hraw.1]
  have hD := tiltNormalizer_pos hp0 hp1 hs
  have hp' := tiltProbability_mem hp0 hp1 hs
  have hDn : 0 < D ^ n := pow_pos hD _
  have hg (k : Fin (n + 1)) : 0 ≤ g k := div_nonneg (hf k) (pow_nonneg hs.le _)
  have hq : countMixture n p f = D ^ n * countMixture n p' g :=
    (tilt_readout_identities hp0 hp1 hs f).1
  have hb : countCenteredMoment n p f - (n : ℝ) * (p' - p) * countMixture n p f =
      D ^ n * countCenteredMoment n p' g :=
    (tilt_readout_identities hp0 hp1 hs f).2
  let q := countMixture n p f
  let b := countOrientation forward (countCenteredMoment n p f)
  let u := countOrientation forward ((n : ℝ) * (p' - p))
  let m := 2 * (n : ℝ) * (r - 1)
  have hb' : b - u * q = D ^ n * countOrientation forward (countCenteredMoment n p' g) := by
    cases forward <;> simp only [b, u, q, countOrientation, Bool.false_eq_true, if_false, if_true]
    · linarith
    · exact hb
  have hm : 0 ≤ m := mul_nonneg (by positivity) (sub_nonneg.mpr hr)
  have hu : |u| ≤ m := by
    have h : (n : ℝ) * |p' - p| ≤ n * (2 * (r - 1)) :=
      mul_le_mul_of_nonneg_left (tiltProbability_shift hp0 hp1 hraw.1 hraw.2)
      (Nat.cast_nonneg (α := ℝ) n)
    have ho (x : ℝ) : |countOrientation forward x| = |x| := by
      cases forward <;> simp [countOrientation]
    dsimp only [u, m]
    rw [ho, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    linarith only [h]
  have hs0 := shifted_positive_part_ratio b u q m (countMixture_nonneg hp0.le hp1.le hf) hm hu
  rw [hb', show q = D ^ n * countMixture n p' g from hq, mul_div_assoc,
    scaled_positive_part_ratio _ _ _ hDn, ← hq] at hs0
  have hH := directionalHardyBound forward hn p' hp'.1 hp'.2 g hg
  have he := Finset.sum_le_sum (s := Finset.univ) (fun i _ => tiltedEdge_bound hp0 hp1 hr hr2 forward f i)
  change (∑ i : Fin n, D ^ n * (countFlux n p' i * (Real.sqrt n + |(i : ℝ) - (n : ℝ) * p'|) *
    max (directedCountJump forward 1 g i) 0)) ≤ (∑ i : Fin n,
      2 * (countFlux n p i * (Real.sqrt n + |(i : ℝ) - (n : ℝ) * p| + 2 * n * (r - 1)) *
        max (directedCountJump forward r f i) 0)) at he
  have he' :
      D ^ n * (∑ i : Fin n, countFlux n p' i * (Real.sqrt n + |(i : ℝ) - (n : ℝ) * p'|) *
        max (directedCountJump forward 1 g i) 0) ≤
      2 * ∑ i : Fin n, countFlux n p i * (Real.sqrt n + |(i : ℝ) - (n : ℝ) * p| + 2 * n * (r - 1)) *
        max (directedCountJump forward r f i) 0 := by
    simpa only [Finset.mul_sum] using he
  calc
    _ ≤ 2 * (D ^ n * ((max (countOrientation forward (countCenteredMoment n p' g)) 0) ^ 2 /
        countMixture n p' g)) + 2 * m ^ 2 * q := hs0
    _ ≤ 2 * (D ^ n * (12 * ∑ i : Fin n, countFlux n p' i *
        (Real.sqrt n + |(i : ℝ) - (n : ℝ) * p'|) * max (directedCountJump forward 1 g i) 0)) +
        2 * m ^ 2 * q := by gcongr
    _ ≤ _ := by
      dsimp [m]
      nlinarith [mul_le_mul_of_nonneg_left he' (by norm_num : (0 : ℝ) ≤ 24)]

private theorem tiltedScore_bound {p r : ℝ} (hn : 0 < n) (hp0 : 0 < p) (hp1 : p < 1)
    (hr : 1 ≤ r) (hr2 : r ≤ 2) (f : Fin (n + 1) → ℝ) (hf : ∀ k, 0 ≤ f k) :
    (countCenteredMoment n p f) ^ 2 / countMixture n p f ≤
      8 * (n : ℝ) ^ 2 * (r - 1) ^ 2 * countMixture n p f +
        48 * ∑ i : Fin n, countFlux n p i *
          (Real.sqrt n + |(i : ℝ) - (n : ℝ) * p| + 2 * n * (r - 1)) *
            (max (directedCountJump true r f i) 0 + max (directedCountJump false r f i) 0) := by
  have hpos := tiltedScore_oneSide hn hp0 hp1 hr hr2 true f hf
  have hneg := tiltedScore_oneSide hn hp0 hp1 hr hr2 false f hf
  have hweight (i : Fin n) : 0 ≤ countFlux n p i *
      (Real.sqrt n + |(i : ℝ) - (n : ℝ) * p| + 2 * n * (r - 1)) :=
    mul_nonneg (countFlux_nonneg hp0.le hp1.le i)
      (add_nonneg (by positivity) (mul_nonneg (by positivity) (sub_nonneg.mpr hr)))
  by_cases hb : 0 ≤ countCenteredMoment n p f
  · simp only [countOrientation, if_true, max_eq_left hb] at hpos
    refine hpos.trans (add_le_add_right (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => ?_))
      (by norm_num : (0 : ℝ) ≤ 48)) _)
    exact mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (le_max_right (directedCountJump false r f i) 0)) (hweight i)
  · simp only [countOrientation, Bool.false_eq_true, if_false, max_eq_left (by linarith :
      0 ≤ -countCenteredMoment n p f), neg_sq] at hneg
    refine hneg.trans (add_le_add_right (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => ?_))
      (by norm_num : (0 : ℝ) ≤ 48)) _)
    exact mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (le_max_right (directedCountJump true r f i) 0)) (hweight i)

private theorem integral_countWeightedDensity (K : Kernel (Fin (n + 1)) Y) [IsMarkovKernel K]
    (w : Fin (n + 1) → ℝ) :
    (∫ y, (∑ k, w k * bernoulliCountOutputDensity K k y) ∂bernoulliCountOutputReference K) =
      ∑ k, w k := by
  rw [integral_finsetSum _ (fun k _ => (integrable_bernoulliCountOutputDensity K k).const_mul (w k))]
  simp_rw [integral_const_mul, integral_bernoulliCountOutputDensity, mul_one]

private theorem fisher_eq_centeredMoment_integral (K : Kernel (Fin (n + 1)) Y) (p : ℝ) :
    bernoulliCountOutputFisher K p =
      (∫ y, (countCenteredMoment n p (fun k => bernoulliCountOutputDensity K k y)) ^ 2 /
        countMixture n p (fun k => bernoulliCountOutputDensity K k y)
        ∂bernoulliCountOutputReference K) / (p * (1 - p)) ^ 2 := by
  unfold bernoulliCountOutputFisher
  rw [← integral_div]
  apply integral_congr_ae
  filter_upwards with y
  have h₂ : bernoulliCountMixtureDerivative K p y =
      countCenteredMoment n p (fun k => bernoulliCountOutputDensity K k y) / (p * (1 - p)) := by
    unfold bernoulliCountMixtureDerivative countCenteredMoment
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [h₂, div_pow]
  exact div_right_comm _ _ _

private theorem centeredMoment_ratio_integrable (K : Kernel (Fin (n + 1)) Y) [IsMarkovKernel K]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Integrable (fun y => (countCenteredMoment n p (fun k => bernoulliCountOutputDensity K k y)) ^ 2 /
      countMixture n p (fun k => bernoulliCountOutputDensity K k y)) (bernoulliCountOutputReference K) := by
  let F := bernoulliCountOutputDensity K
  let w (k : Fin (n + 1)) := countMass n p k * ((k : ℝ) - (n : ℝ) * p) ^ 2
  have hupper : Integrable (fun y => ∑ k, w k * F k y) (bernoulliCountOutputReference K) :=
    integrable_finsetSum _ (fun k _ => (integrable_bernoulliCountOutputDensity K k).const_mul (w k))
  have hf (k : Fin (n + 1)) : Measurable (F k) := measurable_bernoulliCountOutputDensity K k
  have hnum : Measurable (fun y => countCenteredMoment n p (fun k => F k y)) := by
    unfold countCenteredMoment
    exact Finset.measurable_sum _ (fun k _ => (hf k).const_mul _)
  have hden : Measurable (fun y => countMixture n p (fun k => F k y)) := by
    unfold countMixture
    exact Finset.measurable_sum _ (fun k _ => (hf k).const_mul _)
  apply hupper.mono' ((hnum.pow_const _).div hden).aestronglyMeasurable
  filter_upwards with y
  rw [Pi.div_apply, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _)
    (countMixture_nonneg hp0 hp1 (fun k => bernoulliCountOutputDensity_nonneg K k y)))]
  exact countCenteredMoment_ratio_le hp0 hp1 (fun k => bernoulliCountOutputDensity_nonneg K k y)

/-- Arbitrary count post-processing cannot exceed the full Bernoulli sample's
information, with the exact nonprivate coefficient. -/
theorem bernoulliCountOutputFisher_le_raw (K : Kernel (Fin (n + 1)) Y) [IsMarkovKernel K]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    bernoulliCountOutputFisher K p ≤ (n : ℝ) / (p * (1 - p)) := by
  have hd : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
  rw [fisher_eq_centeredMoment_integral]
  have h : (∫ y, (countCenteredMoment n p (fun k => bernoulliCountOutputDensity K k y)) ^ 2 /
      countMixture n p (fun k => bernoulliCountOutputDensity K k y)
      ∂bernoulliCountOutputReference K) ≤ (n : ℝ) * p * (1 - p) := by
    let w (k : Fin (n + 1)) := countMass n p k * ((k : ℝ) - (n : ℝ) * p) ^ 2
    calc
      _ ≤ ∫ y, (∑ k, w k * bernoulliCountOutputDensity K k y) ∂bernoulliCountOutputReference K := by
        apply integral_mono (centeredMoment_ratio_integrable K hp0.le hp1.le)
          (integrable_finsetSum _ (fun k _ => (integrable_bernoulliCountOutputDensity K k).const_mul (w k)))
        intro y
        exact countCenteredMoment_ratio_le hp0.le hp1.le
          (fun k => bernoulliCountOutputDensity_nonneg K k y)
      _ = _ := by
        rw [integral_countWeightedDensity]
        simpa only [w, mul_comm] using bernoulliCountMass_centered_secondMoment n p
  exact (div_le_div_of_nonneg_right h (sq_nonneg _)).trans_eq (by
    field_simp)

private theorem countFlux_weight_sum_le {p r : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hr : 1 ≤ r) (hsmall : (r - 1) * Real.sqrt n ≤ 1) :
    (∑ i : Fin n, countFlux n p i *
      (Real.sqrt n + |(i : ℝ) - (n : ℝ) * p| + 2 * n * (r - 1))) ≤ 4 * n * Real.sqrt n := by
  let z (k : Fin (n + 1)) := (k : ℝ) - (n : ℝ) * p
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hs : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  have hs2 := Real.sq_sqrt hn
  have hmass (k : Fin (n + 1)) : 0 ≤ countMass n p k :=
    bernoulliCountMass_nonneg n hp0.le hp1.le k
  have ha : (∑ k : Fin (n + 1), countMass n p k * |z k|) ≤ Real.sqrt n := by
    have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (R := ℝ) (Finset.univ : Finset (Fin (n + 1)))
      (r := fun k => countMass n p k * |z k|)
      (f := fun k => countMass n p k) (g := fun k => (z k) ^ 2 * countMass n p k)
      (fun k _ => hmass k) (fun k _ => mul_nonneg (sq_nonneg _) (hmass k))
      (fun k _ => le_of_eq (by rw [mul_pow, sq_abs]; ring))
    rw [bernoulliCountMass_sum, one_mul] at hcs
    have hvar := bernoulliCountMass_centered_secondMoment n p
    change (∑ k : Fin (n + 1), (z k) ^ 2 * countMass n p k) = _ at hvar
    rw [hvar] at hcs
    have hp : p * (1 - p) ≤ 1 := by nlinarith [sq_nonneg p]
    have hsum0 : 0 ≤ (∑ k : Fin (n + 1), countMass n p k * |z k|) :=
      Finset.sum_nonneg fun k _ => mul_nonneg (hmass k) (abs_nonneg _)
    exact (sq_le_sq₀ hsum0 hs).mp (hcs.trans (by
      nlinarith [mul_le_mul_of_nonneg_left hp hn]))
  have hns : (n : ℝ) * (r - 1) ≤ Real.sqrt n := by
    nlinarith [mul_le_mul_of_nonneg_left hsmall hs]
  let w (k : Fin (n + 1)) := countMass n p k * (3 * Real.sqrt n + |z k|)
  have hw (k : Fin (n + 1)) : 0 ≤ w k := mul_nonneg (hmass k) (by positivity)
  have hpMass (i : Fin n) : countFlux n p i ≤ (n : ℝ) * countMass n p i := by
    have hi : 0 ≤ (i : ℝ) := by positivity
    have hin : (i : ℝ) ≤ n := by exact_mod_cast i.isLt.le
    apply mul_le_mul_of_nonneg_right _ (hmass i.castSucc)
    have hh := mul_le_mul_of_nonneg_right hp1.le (sub_nonneg.mpr hin)
    linarith
  calc
    _ ≤ ∑ i : Fin n, (n : ℝ) * w i.castSucc := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hW : Real.sqrt n + |(i : ℝ) - (n : ℝ) * p| + 2 * n * (r - 1) ≤
          3 * Real.sqrt n + |(i : ℝ) - (n : ℝ) * p| := by nlinarith
      have hW0 : 0 ≤ Real.sqrt n + |(i : ℝ) - (n : ℝ) * p| + 2 * n * (r - 1) :=
        add_nonneg (add_nonneg hs (abs_nonneg _)) (mul_nonneg (by positivity) (sub_nonneg.mpr hr))
      have h := mul_le_mul (hpMass i) hW hW0 (mul_nonneg hn (hmass i.castSucc))
      dsimp [w, z]
      nlinarith only [h]
    _ ≤ (n : ℝ) * ∑ k : Fin (n + 1), w k := by
      rw [← Finset.mul_sum, Fin.sum_univ_castSucc]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hw _)) hn
    _ ≤ _ := by
      dsimp [w]
      simp_rw [mul_add, Finset.sum_add_distrib, mul_comm (countMass n p _) (3 * Real.sqrt n),
        ← Finset.mul_sum, bernoulliCountMass_sum, mul_one]
      have h' : 3 * Real.sqrt n + (∑ k : Fin (n + 1), countMass n p k * |z k|) ≤
          4 * Real.sqrt n := by linarith only [ha]
      nlinarith only [mul_le_mul_of_nonneg_left h' hn]

private theorem countKernel_centeredMoment_integral_le
    (M : Mechanism Bool Y n) {p ε δ : ℝ} (hn : 0 < n) (hp0 : 0 < p) (hp1 : p < 1)
    (hM : IsApproxDP M ε δ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hr2 : Real.exp ε ≤ 2) (hsmall : (Real.exp ε - 1) * Real.sqrt n ≤ 1) :
    let K := bernoulliCountKernel M
    let F := bernoulliCountOutputDensity K
    (∫ y, (countCenteredMoment n p (fun k => F k y)) ^ 2 / countMixture n p (fun k => F k y)
      ∂bernoulliCountOutputReference K) ≤
      8 * (n : ℝ) ^ 2 * (Real.exp ε - 1) ^ 2 + 384 * δ * n * Real.sqrt n := by
  dsimp only
  let K := bernoulliCountKernel M
  let ν := bernoulliCountOutputReference K
  let F := bernoulliCountOutputDensity K
  let r := Real.exp ε
  let W (i : Fin n) := countFlux n p i *
    (Real.sqrt n + |(i : ℝ) - (n : ℝ) * p| + 2 * n * (r - 1))
  let defect (forward : Bool) (i : Fin n) (y : Y) :=
    max (directedCountJump forward r (fun k => F k y) i) 0
  have hr : 1 ≤ r := Real.one_le_exp hε
  have hW (i : Fin n) : 0 ≤ W i := by
    apply mul_nonneg (countFlux_nonneg hp0.le hp1.le i)
    exact add_nonneg (by positivity) (mul_nonneg (by positivity) (sub_nonneg.mpr hr))
  have hdi (forward : Bool) (i : Fin n) : Integrable (defect forward i) ν := by
    have hf₁ := integrable_bernoulliCountOutputDensity K i.succ
    have hf₀ := integrable_bernoulliCountOutputDensity K i.castSucc
    cases forward
    · exact (hf₀.sub (hf₁.const_mul r)).pos_part
    · exact (hf₁.sub (hf₀.const_mul r)).pos_part
  have hD (forward : Bool) (i : Fin n) : (∫ y, defect forward i y ∂ν) ≤ δ := by
    cases forward
    · exact realDensity_defect_integral_le (bernoulliCountOutput_ac_reference K i.castSucc)
        (bernoulliCountOutput_ac_reference K i.succ) (Real.exp_pos _).le hδ
        (fun A hA => (bernoulliCountKernel_adjacent M hM hε hδ i A hA).2)
    · exact realDensity_defect_integral_le (bernoulliCountOutput_ac_reference K i.succ)
        (bernoulliCountOutput_ac_reference K i.castSucc) (Real.exp_pos _).le hδ
        (fun A hA => (bernoulliCountKernel_adjacent M hM hε hδ i A hA).1)
  have hqi : Integrable (fun y => countMixture n p (fun k => F k y)) ν :=
    integrable_finsetSum _ (fun k _ => (integrable_bernoulliCountOutputDensity K k).const_mul (countMass n p k))
  have hq : (∫ y, countMixture n p (fun k => F k y) ∂ν) = 1 := by
    exact (integral_countWeightedDensity K (fun k => countMass n p k)).trans (bernoulliCountMass_sum n p)
  have hterm (i : Fin n) : Integrable (fun y => W i * (defect true i y + defect false i y)) ν :=
    ((hdi true i).add (hdi false i)).const_mul (W i)
  have hEi : Integrable (fun y => ∑ i, W i * (defect true i y + defect false i y)) ν :=
    integrable_finsetSum _ (fun i _ => hterm i)
  have hE : (∫ y, (∑ i, W i * (defect true i y + defect false i y)) ∂ν) ≤
      2 * δ * (4 * n * Real.sqrt n) := by
    rw [integral_finsetSum _ (fun i _ => hterm i)]
    simp_rw [integral_const_mul, integral_add (hdi true _) (hdi false _)]
    calc
      _ ≤ ∑ i, W i * (δ + δ) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (add_le_add (hD true i) (hD false i)) (hW i)
      _ = (2 * δ) * ∑ i, W i := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (countFlux_weight_sum_le hp0 hp1 hr hsmall) (by positivity)
  have hmain : (∫ y, (countCenteredMoment n p (fun k => F k y)) ^ 2 /
      countMixture n p (fun k => F k y) ∂ν) ≤ ∫ y,
      8 * (n : ℝ) ^ 2 * (r - 1) ^ 2 * countMixture n p (fun k => F k y) +
        48 * ∑ i, W i * (defect true i y + defect false i y) ∂ν := by
    apply integral_mono (centeredMoment_ratio_integrable K hp0.le hp1.le)
      ((hqi.const_mul _).add (hEi.const_mul _))
    intro y
    exact tiltedScore_bound hn hp0 hp1 hr hr2 (fun k => F k y)
      (fun k => bernoulliCountOutputDensity_nonneg K k y)
  rw [integral_add (hqi.const_mul _) (hEi.const_mul _), integral_const_mul, integral_const_mul, hq, mul_one] at hmain
  nlinarith [mul_le_mul_of_nonneg_left hE (by norm_num : (0 : ℝ) ≤ 48)]

/-- Record-level approximate privacy contracts the Fisher information for
every Bernoulli success probability bounded away from zero and one. -/
theorem bernoulliCountKernel_fisher_le (M : Mechanism Bool Y n) {p ξ ε δ : ℝ}
    (hn : 0 < n) (hξ : 0 < ξ) (hp₀ : ξ ≤ p) (hp₁ : p ≤ 1 - ξ)
    (hM : IsApproxDP M ε δ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    bernoulliCountOutputFisher (bernoulliCountKernel M) p ≤
      (512 / ξ ^ 4) * (n : ℝ) * min 1 ((n : ℝ) * (Real.exp ε - 1) ^ 2 + δ * Real.sqrt n) := by
  let v := Real.exp ε - 1
  let D := p * (1 - p)
  let H := (n : ℝ) * v ^ 2 + δ * Real.sqrt n
  have hp : 0 < p := hξ.trans_le hp₀
  have hp' : p < 1 := by linarith
  have hD : 0 < D := mul_pos hp (sub_pos.mpr hp')
  have hD1 : D ≤ 1 := by dsimp [D]; nlinarith [sq_nonneg p]
  have hξ₂ : ξ ^ 2 ≤ D := by
    rw [pow_two]
    exact mul_le_mul hp₀ (by linarith) hξ.le hp.le
  have hξ₄ : ξ ^ 4 ≤ D ^ 2 := by
    rw [show ξ ^ 4 = (ξ ^ 2) ^ 2 by ring]
    exact (sq_le_sq₀ (sq_nonneg _) hD.le).mpr hξ₂
  have hξ₄pos : 0 < ξ ^ 4 := pow_pos hξ _
  have hnR : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hN : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hv : 0 ≤ v := sub_nonneg.mpr (Real.one_le_exp hε)
  have hs : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  have hs1 : 1 ≤ Real.sqrt n := by simpa using Real.sqrt_le_sqrt hN
  have hs2 := Real.sq_sqrt hnR
  change bernoulliCountOutputFisher (bernoulliCountKernel M) p ≤ (512 / ξ ^ 4) * n * min 1 H
  by_cases hH : H ≤ 1
  · have hsmall : v * Real.sqrt n ≤ 1 := by
      apply (sq_le_sq₀ (mul_nonneg hv hs) (by norm_num)).mp
      rw [mul_pow, hs2]
      dsimp [H] at hH
      nlinarith [mul_nonneg hδ hs]
    have hr2 : Real.exp ε ≤ 2 := by
      have h := mul_le_mul_of_nonneg_left hs1 hv
      dsimp [v] at *
      linarith
    rw [min_eq_right hH, fisher_eq_centeredMoment_integral]
    have hcomp := countKernel_centeredMoment_integral_le M hn hp hp' hM hε hδ hr2 hsmall
    dsimp only at hcomp
    have hnum : 0 ≤ 8 * (n : ℝ) ^ 2 * v ^ 2 + 384 * δ * n * Real.sqrt n := by positivity
    calc
      _ ≤ (8 * (n : ℝ) ^ 2 * v ^ 2 + 384 * δ * n * Real.sqrt n) / D ^ 2 :=
        div_le_div_of_nonneg_right hcomp (sq_nonneg D)
      _ ≤ (8 * (n : ℝ) ^ 2 * v ^ 2 + 384 * δ * n * Real.sqrt n) / ξ ^ 4 :=
        div_le_div_of_nonneg_left hnum hξ₄pos hξ₄
      _ ≤ _ := by
        apply (div_le_iff₀ hξ₄pos).mpr
        have heq : ((512 / ξ ^ 4) * (n : ℝ) * H) * ξ ^ 4 = 512 * n * H := by field_simp
        rw [heq]
        dsimp [H]
        nlinarith [mul_nonneg (sq_nonneg (n : ℝ)) (sq_nonneg v), mul_nonneg (mul_nonneg hδ hnR) hs]
  · rw [min_eq_left (le_of_not_ge hH), mul_one]
    have hD₂ : D ^ 2 ≤ D := by nlinarith [mul_nonneg hD.le (sub_nonneg.mpr hD1)]
    calc
      _ ≤ (n : ℝ) / D := bernoulliCountOutputFisher_le_raw _ hp hp'
      _ ≤ (n : ℝ) / ξ ^ 4 := div_le_div_of_nonneg_left hnR hξ₄pos (hξ₄.trans hD₂)
      _ ≤ _ := by
        apply (div_le_iff₀ hξ₄pos).mpr
        have heq : ((512 / ξ ^ 4) * (n : ℝ)) * ξ ^ 4 = 512 * n := by field_simp
        rw [heq]
        linarith

end FormalDP
