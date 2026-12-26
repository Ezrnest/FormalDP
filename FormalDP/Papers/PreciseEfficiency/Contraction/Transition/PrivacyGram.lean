import FormalDP.Papers.PreciseEfficiency.Contraction.Transition.PriorGram
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import FormalDP.Statistics.Experiments.Counts
import FormalDP.Papers.PreciseEfficiency.Reductions.FiniteAlphabet.Configuration
import FormalDP.Papers.PreciseEfficiency.Contraction.PrivacyDominated.Barycentric
import Mathlib.Analysis.Convex.Combination

/-!
# Papers / PreciseEfficiency / Contraction / Transition / PrivacyGram

Uniform bounds on count-channel likelihood ratios control the privacy part of the Gram matrix.
-/

section

/-! The prior part of `eq:trans-prior-gram`: uniform convergence on compact simplex interiors. -/
noncomputable section
open Filter
open scoped Topology Matrix.Norms.Elementwise
namespace FormalDP

/-- The normalized remainder after writing n=x³ and the central radius as x². -/
def countPriorCubicRemainder (η x : ℝ) : ℝ :=
  4 / η^2 * x⁻¹^3 + 16 / η^4 * x⁻¹ + 16 / η^4 * x⁻¹^5 +
    16 / η^3 * x⁻¹^2 + 16 / η^3 * x⁻¹^4 + 32 / η^4 * x⁻¹^3

/-- The normalized tail is a fixed polynomial times an exponentially decreasing function. -/
def countPriorCubicTail (d : ℕ) (η x : ℝ) : ℝ :=
  2 * (d + 1 : ℝ) * (η⁻¹^2 * (x^9 * Real.exp (-2*x)) +
    2 / η * (x^6 * Real.exp (-2*x)) +
    (1 + 4 / η^2) * (x^3 * Real.exp (-2*x)))

/-- Exact scale change, with no asymptotic remainder hidden in the identity. -/
theorem countPriorGramErrorBound_cubic (d n : ℕ) {η x : ℝ} (hη : η ≠ 0)
    (hx : x ≠ 0) (hn : (n : ℝ) = x^3) (δ : ℝ) :
    (n : ℝ) * countPriorGramErrorBound d n η (x^2) δ =
      2 * δ / η + (1 + δ⁻¹) * countPriorCubicRemainder η x + countPriorCubicTail d η x := by
  unfold countPriorGramErrorBound countPriorRemainderBound countPriorCubicRemainder countPriorCubicTail
  rw [hn]
  have he : -2 * (x^2)^2 / x^3 = -2*x := by field_simp
  rw [he]
  field_simp
  ring

/-- The central normalized remainder tends to zero in the cubic coordinate. -/
theorem countPriorCubicRemainder_tendsto (η : ℝ) :
    Tendsto (countPriorCubicRemainder η) atTop (𝓝 0) := by
  have hi : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h := (((((hi.pow 3).const_mul (4 / η^2)).add (hi.const_mul (16 / η^4))).add
    ((hi.pow 5).const_mul (16 / η^4))).add ((hi.pow 2).const_mul (16 / η^3))).add
    ((hi.pow 4).const_mul (16 / η^3))
  convert! h.add ((hi.pow 3).const_mul (32 / η^4)) using 1; simp

/-- The complete normalized polynomial tail tends to zero. -/
theorem countPriorCubicTail_tendsto (d : ℕ) (η : ℝ) :
    Tendsto (countPriorCubicTail d η) atTop (𝓝 0) := by
  have ht (k : ℕ) : Tendsto (fun x : ℝ => x^k * Real.exp (-2*x)) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ) 2 (by norm_num)
  convert!
    ((((ht 9).const_mul (η⁻¹^2)).add ((ht 6).const_mul (2 / η))).add
      ((ht 3).const_mul (1 + 4 / η^2))).const_mul (2 * (d + 1 : ℝ)) using 1; simp


/-- Cubic coordinate for the n^(2/3) central radius. -/
def countPriorCubicScale (n : ℕ) : ℝ := (n : ℝ) ^ (1 / 3 : ℝ)

/-- The cubic coordinate gives the sample size exactly, also at zero. -/
theorem countPriorCubicScale_cube (n : ℕ) : (countPriorCubicScale n)^3 = (n : ℝ) := by
  unfold countPriorCubicScale
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
  norm_num

/-- The scale diverges along all sample sizes, not only a cubic subsequence. -/
theorem countPriorCubicScale_tendsto : Tendsto countPriorCubicScale atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop

/-- The central radius is eventually inside the deterministic interior region. -/
theorem countPriorCubicScale_eventually {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ 0 < countPriorCubicScale n ∧
      (countPriorCubicScale n)^2 ≤ (n : ℝ) * η / 2 := by
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    countPriorCubicScale_tendsto.eventually (eventually_gt_atTop (0 : ℝ)),
    countPriorCubicScale_tendsto.eventually (eventually_ge_atTop (2 / η))] with n hn hx hb
  refine ⟨hn, hx, ?_⟩
  have h1 : 2 ≤ countPriorCubicScale n * η := (div_le_iff₀ hη).mp hb
  have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (countPriorCubicScale n))
  rw [← countPriorCubicScale_cube n]
  nlinarith

/-- For fixed balancing weight, the normalized explicit bound tends to 2δ/η. -/
theorem countPriorGramErrorBound_tendsto (d : ℕ) {η : ℝ} (hη : 0 < η) (δ : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ) *
      countPriorGramErrorBound d n η ((countPriorCubicScale n)^2) δ) atTop (𝓝 (2 * δ / η)) := by
  have h := (((tendsto_const_nhds (x := 2 * δ / η)).add
    ((countPriorCubicRemainder_tendsto η).const_mul (1 + δ⁻¹))).add
    (countPriorCubicTail_tendsto d η)).comp countPriorCubicScale_tendsto
  have h' : Tendsto (fun n : ℕ => 2 * δ / η +
      (1 + δ⁻¹) * countPriorCubicRemainder η (countPriorCubicScale n) +
      countPriorCubicTail d η (countPriorCubicScale n)) atTop (𝓝 (2 * δ / η)) := by
    convert! h using 1; simp
  apply h'.congr'
  filter_upwards [countPriorCubicScale_eventually hη] with n hn
  exact (countPriorGramErrorBound_cubic d n hη.ne' hn.2.1.ne'
    (countPriorCubicScale_cube n).symm δ).symm

/-- The actual prior Gram converges uniformly over every compact simplex interior.
This closes `eq:trans-prior-gram` in the explicit matrix norm. -/
theorem countPriorGram_uniform_on_compact {d : ℕ}
    (K : Set (CategoricalParameter d)) (hK : IsCompact K) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ q ∈ K,
      ‖(n : ℝ) • countPriorGram q n - categoricalPrecision q.val‖ < ε := by
  obtain ⟨η, hη, _, hbound⟩ := countPriorGram_compact_error_bound K hK
  intro ε hε
  let δ := ε * η / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hlim : 2 * δ / η < ε := by dsimp [δ]; field_simp; nlinarith
  have he := (countPriorGramErrorBound_tendsto d hη δ).eventually (eventually_lt_nhds hlim)
  have hev : ∀ᶠ n : ℕ in atTop, ∀ q ∈ K,
      ‖(n : ℝ) • countPriorGram q n - categoricalPrecision q.val‖ < ε := by
    filter_upwards [he, countPriorCubicScale_eventually hη] with n he hn
    intro q hq
    have hb := hbound n ((countPriorCubicScale n)^2) δ hn.1 (sq_nonneg _) hδ hn.2.2 q hq
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hnn : (n : ℝ) ≠ 0 := by exact_mod_cast hn.1.ne'
    have hid : (n : ℝ) • countPriorGram q n - categoricalPrecision q.val =
        (n : ℝ) • (countPriorGram q n - (n : ℝ)⁻¹ • categoricalPrecision q.val) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hnn, one_smul]
    rw [hid, norm_smul, Real.norm_eq_abs, abs_of_nonneg hn0]
    exact (mul_le_mul_of_nonneg_left hb hn0).trans_lt he
  exact eventually_atTop.mp hev


/-- Topological uniform convergence of the actual normalized prior Gram. -/
theorem countPriorGram_tendstoUniformlyOn {d : ℕ}
    (K : Set (CategoricalParameter d)) (hK : IsCompact K) :
    TendstoUniformlyOn (fun n : ℕ => fun q : CategoricalParameter d =>
      (n : ℝ) • countPriorGram q n) (fun q => categoricalPrecision q.val) atTop K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := countPriorGram_uniform_on_compact K hK ε hε
  filter_upwards [eventually_ge_atTop N] with n hn
  intro q hq
  simpa only [dist_eq_norm, norm_sub_rev] using hN n hn q hq

end FormalDP
end

end

section

/-! Actual count-channel star families and their finite-alphabet Gram representation.
Manuscript: the star-family step preceding `eq:trans-privacy-weighted-gram`. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace BigOperators
namespace FormalDP
variable {d n : ℕ} {Y : Type*} [MeasurableSpace Y]

/-- The actual family obtained by adjoining each possible category to the same background count. -/
def Mechanism.countStar (M : Mechanism (Option (Fin d)) Y (n + 1))
    (c : DatasetCountProfile (Option (Fin d)) n) : Kernel (Option (Fin d)) Y :=
  M.countChannel.comap (countExtend c) (measurable_of_countable _)

instance Mechanism.countStar_isMarkov (M : Mechanism (Option (Fin d)) Y (n + 1))
    (c : DatasetCountProfile (Option (Fin d)) n) : IsMarkovKernel (M.countStar c) := by
  unfold Mechanism.countStar
  infer_instance

/-- Every pair in the star obeys the original single-record privacy budget. -/
theorem Mechanism.countStar_renyi (M : Mechanism (Option (Fin d)) Y (n + 1))
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hM : IsZCDP M ρ)
    (c : DatasetCountProfile (Option (Fin d)) n) (a b : Option (Fin d)) (r : RenyiOrder) :
    renyiDivergence r (M.countStar c a) (M.countStar c b) ≤ ((r : ℝ) * ρ : ℝ) := by
  by_cases hab : a = b
  · subst b
    rw [renyiDivergence_self]
    exact EReal.coe_nonneg.mpr (mul_nonneg (zero_le_one.trans r.property.le) hρ)
  · exact M.countChannel_renyi_le hM _ _ (countExtend_adjacent c hab) r

/-- Mixing at the baseline gives exactly the baseline output law. -/
theorem Mechanism.countStar_baseline (M : Mechanism (Option (Fin d)) Y (n + 1))
    (c : DatasetCountProfile (Option (Fin d)) n) :
    M.countStar c ∘ₘ Measure.dirac none = M.countStar c none :=
  Measure.dirac_bind (M.countStar c).measurable _

/-- Actual likelihood differences are L², with no countability assumption on the output space. -/
theorem Mechanism.countStar_difference_memLp (M : Mechanism (Option (Fin d)) Y (n + 1))
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hM : IsZCDP M ρ)
    (c : DatasetCountProfile (Option (Fin d)) n) (a b : Option (Fin d)) :
    MemLp (fun y => likelihoodRatio (M.countStar c a) (M.countStar c none) y -
      likelihoodRatio (M.countStar c b) (M.countStar c none) y) 2 (M.countStar c none) := by
  have h := barycentric_difference_memLp_joint (M.countStar c) (Measure.dirac none)
    (fun s => jointDensityOfCountable (M.countStar c) (M.countStar c s)) hρ hρ1
    (M.countStar_renyi hρ hM c) b a
  rwa [M.countStar_baseline] at h

/-- Pairwise squared L² distances have the same family-independent sharp first-order bound. -/
theorem Mechanism.countStar_difference_energy (M : Mechanism (Option (Fin d)) Y (n + 1))
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hM : IsZCDP M ρ)
    (c : DatasetCountProfile (Option (Fin d)) n) (a b : Option (Fin d)) :
    (∫ y, (likelihoodRatio (M.countStar c a) (M.countStar c none) y -
      likelihoodRatio (M.countStar c b) (M.countStar c none) y)^2 ∂M.countStar c none) ≤
      2 * ρ * (1 + barycentricRemainder ρ) := by
  have h := (barycentric_energy_bound_joint (M.countStar c) (Measure.dirac none)
    (fun s => jointDensityOfCountable (M.countStar c) (M.countStar c s)) hρ hρ1
    (M.countStar_renyi hρ.le hM c) b a).2
  rwa [M.countStar_baseline, barycentric_bound_factorization hρ] at h


/-- The actual unweighted privacy Gram of a star, under its baseline output law. -/
def Mechanism.countStarGram (M : Mechanism (Option (Fin d)) Y (n + 1))
    (c : DatasetCountProfile (Option (Fin d)) n) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => ∫ y, (likelihoodRatio (M.countStar c (some i)) (M.countStar c none) y - 1) *
    (likelihoodRatio (M.countStar c (some j)) (M.countStar c none) y - 1) ∂M.countStar c none

/-- Each actual star Gram is exactly the common barycentric factor times a feasible matrix.
The factor is independent of the star, parameter, and private mechanism. -/
theorem Mechanism.countStarGram_representation (M : Mechanism (Option (Fin d)) Y (n + 1))
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hM : IsZCDP M ρ)
    (c : DatasetCountProfile (Option (Fin d)) n) :
    ∃ J ∈ categoricalGramRegion d,
      M.countStarGram c = (2 * ρ * (1 + barycentricRemainder ρ)) • J := by
  let μ := M.countStar c none
  let f (a : Option (Fin d)) (y : Y) : ℝ :=
    likelihoodRatio (M.countStar c a) μ y - likelihoodRatio μ μ y
  have hf (a : Option (Fin d)) : MemLp (f a) 2 μ :=
    M.countStar_difference_memLp hρ.le hρ1 hM c a none
  let v (a : Option (Fin d)) : Lp ℝ 2 μ := (hf a).toLp (f a)
  have hd (a b : Option (Fin d)) : ‖v a - v b‖^2 ≤ 2 * ρ * (1 + barycentricRemainder ρ) := by
    have he : ‖v a - v b‖^2 = ∫ y,
        (likelihoodRatio (M.countStar c a) μ y - likelihoodRatio (M.countStar c b) μ y)^2 ∂μ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (v a) (v b), (hf a).coeFn_toLp, (hf b).coeFn_toLp] with y hy ha hb
      change (v a) y = f a y at ha
      change (v b) y = f b y at hb
      rw [hy]
      simp only [Pi.sub_apply, ha, hb, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, f]
      ring
    rw [he]
    exact M.countStar_difference_energy hρ hρ1 hM c a b
  have hC : 0 < 2 * ρ * (1 + barycentricRemainder ρ) := by
    rw [← barycentric_bound_factorization hρ]
    have he : 1 < Real.exp (2 * ρ) := Real.one_lt_exp_iff.mpr (by positivity)
    have hp : 0 ≤ (Real.exp 72 + Real.exp 20) * ρ * Real.sqrt ρ := by positivity
    linarith
  obtain ⟨J, hJ, hG⟩ := categoricalGram_exists_scaled v hC hd
  refine ⟨J, hJ, ?_⟩
  rw [← hG]
  ext i j
  change (∫ y, (likelihoodRatio (M.countStar c (some i)) μ y - 1) *
    (likelihoodRatio (M.countStar c (some j)) μ y - 1) ∂μ) =
      ⟪v (some i) - v none, v (some j) - v none⟫
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (v (some i)) (v none), Lp.coeFn_sub (v (some j)) (v none),
    (hf (some i)).coeFn_toLp, (hf (some j)).coeFn_toLp, (hf none).coeFn_toLp,
    μ.rnDeriv_self] with y hi hj hfi hfj hf0 hs
  change (v (some i)) y = f (some i) y at hfi
  change (v (some j)) y = f (some j) y at hfj
  change (v none) y = f none y at hf0
  rw [hi, hj]
  change ((M.countStar c none).rnDeriv μ) y = 1 at hs
  simp [Pi.sub_apply, hfi, hfj, hf0, f, likelihoodRatio, hs, mul_comm]


/-- Averaging star matrices under the genuine background count law stays in the same region. -/
theorem Mechanism.countStarGram_average_representation
    (M : Mechanism (Option (Fin d)) Y (n + 1))
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hM : IsZCDP M ρ)
    (q : CategoricalParameter d) :
    ∃ J ∈ categoricalGramRegion d,
      (∑ c : DatasetCountProfile (Option (Fin d)) n,
        (iidCountLaw (categoricalLaw q) n).real {c} • M.countStarGram c) =
          (2 * ρ * (1 + barycentricRemainder ρ)) • J := by
  classical
  choose J hJ he using M.countStarGram_representation hρ hρ1 hM
  let w (c : DatasetCountProfile (Option (Fin d)) n) := (iidCountLaw (categoricalLaw q) n).real {c}
  have hw : (∑ c, w c) = 1 := by
    simp only [w, sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
  refine ⟨∑ c, w c • J c, ?_, ?_⟩
  · exact (categoricalGramRegion_convex d).sum_mem (fun _ _ => measureReal_nonneg) hw (fun c _ => hJ c)
  · rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro c _
    rw [he c, smul_smul, smul_smul]
    congr 1
    exact mul_comm _ _


/-- Exact coefficient for extending a background count by one category. -/
def countExtensionWeight (q : CategoricalParameter d)
    (c : DatasetCountProfile (Option (Fin d)) n) (a : Option (Fin d)) : ℝ :=
  (n + 1 : ℝ) * categoricalWeight q.val a / ((c.val a : ℝ) + 1)

/-- The pairwise weight introduced by the actual background-count change of variables. -/
def countPrivacyWeight (q : CategoricalParameter d)
    (c : DatasetCountProfile (Option (Fin d)) n) (i j : Fin d) : ℝ :=
  countExtensionWeight q c (some i) * countExtensionWeight q c (some j) / countExtensionWeight q c none

/-- Extension weights are strictly positive at every attainable background count. -/
theorem countExtensionWeight_pos (q : CategoricalParameter d)
    (c : DatasetCountProfile (Option (Fin d)) n) (a : Option (Fin d)) : 0 < countExtensionWeight q c a := by
  have hq := categoricalWeight_pos q a
  unfold countExtensionWeight
  positivity

/-- The actual privacy difference at an extension is the star likelihood increment with its exact weight. -/
theorem Mechanism.countPrivacyDifference_extension (M : Mechanism (Option (Fin d)) Y (n + 1))
    (q : CategoricalParameter d) (c : DatasetCountProfile (Option (Fin d)) n) (i : Fin d) (y : Y) :
    M.countPrivacyDifference q i (countExtend c none, y) =
      (countExtensionWeight q c (some i) / countExtensionWeight q c none) *
        (likelihoodRatio (M.countStar c (some i)) (M.countStar c none) y - 1) := by
  rw [Mechanism.countPrivacyDifference, dite_eq_left (countExtend_pos c none), countExtend_shift]
  simp only [countExtend_coordinate, reduceCtorEq, ↓reduceIte,
    Nat.add_zero, Nat.cast_add, Nat.cast_one, countExtensionWeight, Mechanism.countStar,
    Kernel.comap_apply, likelihoodRatio]
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  have h0 := (categoricalWeight_pos q none).ne'
  have hc : (c.val none : ℝ) + 1 ≠ 0 := by positivity
  have hi : (c.val (some i) : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- Each conditional product is exactly its pair of weights times the actual star Gram entry. -/
theorem Mechanism.countPrivacyGram_extension_integral (M : Mechanism (Option (Fin d)) Y (n + 1))
    (q : CategoricalParameter d) (c : DatasetCountProfile (Option (Fin d)) n) (i j : Fin d) :
    (∫ y, M.countPrivacyDifference q i (countExtend c none, y) *
      M.countPrivacyDifference q j (countExtend c none, y) ∂M.countChannel (countExtend c none)) =
      (countExtensionWeight q c (some i) / countExtensionWeight q c none) *
      (countExtensionWeight q c (some j) / countExtensionWeight q c none) * M.countStarGram c i j := by
  simp_rw [M.countPrivacyDifference_extension]
  have he : (fun y => (countExtensionWeight q c (some i) / countExtensionWeight q c none *
      (likelihoodRatio (M.countStar c (some i)) (M.countStar c none) y - 1)) *
      (countExtensionWeight q c (some j) / countExtensionWeight q c none *
      (likelihoodRatio (M.countStar c (some j)) (M.countStar c none) y - 1))) =
    (fun y => ((countExtensionWeight q c (some i) / countExtensionWeight q c none) *
      (countExtensionWeight q c (some j) / countExtensionWeight q c none)) *
      ((likelihoodRatio (M.countStar c (some i)) (M.countStar c none) y - 1) *
       (likelihoodRatio (M.countStar c (some j)) (M.countStar c none) y - 1))) := by funext y; ring
  rw [he, integral_const_mul]
  rfl

/-- Reindexing the full joint privacy Gram gives exactly the weighted star Gram sum. -/
theorem Mechanism.countPrivacyGram_weighted_sum (M : Mechanism (Option (Fin d)) Y (n + 1))
    {ρ : ℝ} (hM : IsZCDP M ρ) (q : CategoricalParameter d) (i j : Fin d) :
    M.countPrivacyGram q i j = ∑ c : DatasetCountProfile (Option (Fin d)) n,
      (iidCountLaw (categoricalLaw q) n {c}).toReal * countPrivacyWeight q c i j * M.countStarGram c i j := by
  let F (m : DatasetCountProfile (Option (Fin d)) (n + 1)) :=
    ∫ y, M.countPrivacyDifference q i (m, y) * M.countPrivacyDifference q j (m, y) ∂M.countChannel m
  have hi : Integrable F (iidCountLaw (categoricalLaw q) (n + 1)) :=
    ((SimpleFunc.ofFinite F).memLp_of_isFiniteMeasure 1 _).integrable le_rfl
  change (∫ z, M.countPrivacyDifference q i z * M.countPrivacyDifference q j z
    ∂(iidCountLaw (categoricalLaw q) (n + 1) ⊗ₘ M.countChannel)) = _
  rw [Measure.integral_compProd (M.countPrivacyDifference_product_integrable hM q i j)]
  change (∫ m, F m ∂iidCountLaw (categoricalLaw q) (n + 1)) = _
  rw [integral_fintype hi]
  change (∑ m, (iidCountLaw (categoricalLaw q) (n + 1) {m}).toReal * F m) = _
  have hp := count_positive_sum (n := n + 1) none
    (fun m => (iidCountLaw (categoricalLaw q) (n + 1) {m}).toReal * F m)
  have hz : (∑ m : {m : DatasetCountProfile (Option (Fin d)) (n + 1) // m.val none = 0},
      (iidCountLaw (categoricalLaw q) (n + 1) {m.val}).toReal * F m.val) = 0 := by
    apply Finset.sum_eq_zero
    intro m _
    simp [F, Mechanism.countPrivacyDifference, m.property]
  rw [hz, sub_zero] at hp
  rw [← hp, categoricalCount_extend_sum]
  apply Finset.sum_congr rfl
  intro c _
  change (iidCountLaw (categoricalLaw q) n {c}).toReal * countExtensionWeight q c none *
    F (countExtend c none) = _
  unfold F
  rw [M.countPrivacyGram_extension_integral]
  unfold countPrivacyWeight
  have h0 := (countExtensionWeight_pos q c none).ne'
  field_simp


/-- The explicit error introduced by the background-count weights. -/
def countPrivacyWeightError (q : CategoricalParameter d)
    (J : DatasetCountProfile (Option (Fin d)) n → Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of (fun i j => ∑ c, (iidCountLaw (categoricalLaw q) n {c}).toReal *
    (countPrivacyWeight q c i j - 1) * J c i j)

/-- Exact weighted Gram decomposition with one common feasible family and its feasible average.
This closes `eq:trans-privacy-weighted-gram`; only the explicit weight error remains to estimate. -/
theorem Mechanism.countPrivacyGram_weighted_decomposition
    (M : Mechanism (Option (Fin d)) Y (n + 1)) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hM : IsZCDP M ρ) (q : CategoricalParameter d) :
    ∃ J : DatasetCountProfile (Option (Fin d)) n → Matrix (Fin d) (Fin d) ℝ,
      (∀ c, J c ∈ categoricalGramRegion d) ∧
      (∑ c, (iidCountLaw (categoricalLaw q) n {c}).toReal • J c) ∈ categoricalGramRegion d ∧
      M.countPrivacyGram q = (2 * ρ * (1 + barycentricRemainder ρ)) •
        ((∑ c, (iidCountLaw (categoricalLaw q) n {c}).toReal • J c) +
          countPrivacyWeightError q J) := by
  classical
  choose J hJ hG using M.countStarGram_representation hρ hρ1 hM
  refine ⟨J, hJ, ?_, ?_⟩
  · apply (categoricalGramRegion_convex d).sum_mem
    · intro c _; exact ENNReal.toReal_nonneg
    · exact categoricalCount_mass_sum q
    · intro c _; exact hJ c
  · ext i j
    rw [M.countPrivacyGram_weighted_sum hM q i j]
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sum_apply, countPrivacyWeightError, Matrix.of_apply, smul_eq_mul]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    rw [hG c]
    simp only [Matrix.smul_apply, smul_eq_mul]
    ring

end FormalDP
end

end

section

/-! Uniform control of the explicit weight error in `eq:trans-privacy-weighted-gram`. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators Topology Matrix.Norms.Elementwise
namespace FormalDP
variable {d n : ℕ}

/-- Extension weights are globally bounded by the total sample size. -/
theorem countExtensionWeight_le (q : CategoricalParameter d)
    (c : DatasetCountProfile (Option (Fin d)) n) (a : Option (Fin d)) :
    countExtensionWeight q c a ≤ (n + 1 : ℝ) := by
  have hd : (0 : ℝ) < (c.val a : ℝ) + 1 := by positivity
  have hq := mul_le_mul_of_nonneg_left (categoricalWeight_le_one q a)
    (show (0 : ℝ) ≤ n + 1 by positivity)
  unfold countExtensionWeight
  apply (div_le_iff₀ hd).mpr
  have hc : (0 : ℝ) ≤ c.val a := Nat.cast_nonneg _
  nlinarith

/-- The reciprocal baseline weight is bounded on the entire count lattice. -/
theorem countExtensionWeight_inv_le (q : CategoricalParameter d)
    (c : DatasetCountProfile (Option (Fin d)) n) (a : Option (Fin d))
    {η : ℝ} (hη : 0 < η) (hq : η ≤ categoricalWeight q.val a) :
    (countExtensionWeight q c a)⁻¹ ≤ η⁻¹ := by
  have hc : (c.val a : ℝ) ≤ n := by
    exact_mod_cast (countRepresentative_counts c ▸ datasetCounts_le (countRepresentative c) a)
  have hq' := mul_le_mul_of_nonneg_left hq (show (0 : ℝ) ≤ n + 1 by positivity)
  have hp := categoricalWeight_pos q a
  unfold countExtensionWeight
  rw [inv_div, ← one_div η]
  apply (div_le_div_iff₀ (show 0 < (n + 1 : ℝ) * categoricalWeight q.val a by positivity) hη).mpr
  have h := mul_le_mul_of_nonneg_right (show (c.val a : ℝ) + 1 ≤ (n + 1 : ℝ) by linarith) hη.le
  simpa only [one_mul] using h.trans hq'


/-- Global bound for the pairwise weight error, used only on the exponentially small tail. -/
theorem countPrivacyWeight_abs_sub_one_le (q : CategoricalParameter d)
    (c : DatasetCountProfile (Option (Fin d)) n) (i j : Fin d)
    {η : ℝ} (hη : 0 < η) (hq : η ≤ categoricalWeight q.val none) :
    |countPrivacyWeight q c i j - 1| ≤ (n + 1 : ℝ)^2 / η + 1 := by
  have h0 := (countExtensionWeight_pos q c none).le
  have hi := (countExtensionWeight_pos q c (some i)).le
  have hj := (countExtensionWeight_pos q c (some j)).le
  have hb := mul_le_mul (countExtensionWeight_le q c (some i))
    (countExtensionWeight_le q c (some j)) hj (by positivity)
  have hw := mul_le_mul hb (countExtensionWeight_inv_le q c none hη hq)
    (inv_nonneg.mpr h0) (by positivity)
  have hp : 0 ≤ countPrivacyWeight q c i j := by unfold countPrivacyWeight; positivity
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg hp, abs_one]
  apply add_le_add _ le_rfl
  simpa only [countPrivacyWeight, div_eq_mul_inv, pow_two] using hw

/-- Exact centered-count identity for an extension weight. -/
theorem countExtensionWeight_sub_one (q : CategoricalParameter d)
    (c : DatasetCountProfile (Option (Fin d)) n) (a : Option (Fin d)) :
    countExtensionWeight q c a - 1 =
      -(centeredCountCoordinate q c a + 1 - categoricalWeight q.val a) / ((c.val a : ℝ) + 1) := by
  have hc : (c.val a : ℝ) + 1 ≠ 0 := by positivity
  unfold countExtensionWeight centeredCountCoordinate
  field_simp
  ring

/-- Uniform central bound, valid for the baseline and every nonbaseline category. -/
theorem countExtensionWeight_central_le (q : CategoricalParameter d)
    (c : DatasetCountProfile (Option (Fin d)) n) (a : Option (Fin d)) (hn : 0 < n)
    {η t : ℝ} (hη : 0 < η) (hq : η ≤ categoricalWeight q.val a)
    (ht : |centeredCountCoordinate q c a| ≤ t) (htn : t ≤ (n : ℝ) * η / 2) :
    |countExtensionWeight q c a - 1| ≤ 2 * (t + 1) / ((n : ℝ) * η) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ht0 : 0 ≤ t := (abs_nonneg _).trans ht
  have hd : (n : ℝ) * η / 2 ≤ (c.val a : ℝ) + 1 := by
    have h1 := (abs_le.mp ht).1
    have h2 := mul_le_mul_of_nonneg_left hq hn'.le
    dsimp only [centeredCountCoordinate] at h1
    linarith
  have hp : 0 < (n : ℝ) * η / 2 := by positivity
  have hqa := categoricalWeight_pos q a
  have hqa1 := categoricalWeight_le_one q a
  have hnum : |centeredCountCoordinate q c a + 1 - categoricalWeight q.val a| ≤ t + 1 := by
    have h := abs_add_le (centeredCountCoordinate q c a) (1 - categoricalWeight q.val a)
    rw [abs_of_nonneg (sub_nonneg.mpr hqa1)] at h
    have he : centeredCountCoordinate q c a + 1 - categoricalWeight q.val a =
        centeredCountCoordinate q c a + (1 - categoricalWeight q.val a) := by ring
    rw [he]
    linarith
  rw [countExtensionWeight_sub_one, abs_div, abs_neg, abs_of_pos (show 0 < (c.val a : ℝ) + 1 by positivity)]
  calc
    _ ≤ (t + 1) / ((n : ℝ) * η / 2) := div_le_div₀ (by positivity) hnum hp hd
    _ = _ := by ring


/-- Uniform central estimate for the pairwise weight, requiring no extra small-error hypothesis. -/
theorem countPrivacyWeight_central_le (q : CategoricalParameter d)
    (c : DatasetCountProfile (Option (Fin d)) n) (i j : Fin d) (hn : 0 < n)
    {η t : ℝ} (hη : 0 < η) (hq : ∀ a, η ≤ categoricalWeight q.val a)
    (hc : ∀ a, |centeredCountCoordinate q c a| ≤ t) (htn : t ≤ (n : ℝ) * η / 2) :
    |countPrivacyWeight q c i j - 1| ≤
      ((2 * (t + 1) / ((n : ℝ) * η))^2 + 3 * (2 * (t + 1) / ((n : ℝ) * η))) / η := by
  let E := 2 * (t + 1) / ((n : ℝ) * η)
  let a := countExtensionWeight q c (some i)
  let b := countExtensionWeight q c (some j)
  let z := countExtensionWeight q c none
  have hE : 0 ≤ E := by
    have ht : 0 ≤ t := (abs_nonneg _).trans (hc none)
    dsimp [E]; positivity
  have ha : |a - 1| ≤ E := countExtensionWeight_central_le q c (some i) hn hη (hq _) (hc _) htn
  have hb : |b - 1| ≤ E := countExtensionWeight_central_le q c (some j) hn hη (hq _) (hc _) htn
  have hz : |z - 1| ≤ E := countExtensionWeight_central_le q c none hn hη (hq _) (hc _) htn
  have hprod : |a * b - 1| ≤ E^2 + 2 * E := by
    have he : a * b - 1 = (a - 1) * (b - 1) + (a - 1) + (b - 1) := by ring
    have htri := (abs_add_le ((a-1)*(b-1)+(a-1)) (b-1)).trans
      (add_le_add (abs_add_le _ _) le_rfl)
    rw [abs_mul] at htri
    have hm := mul_le_mul ha hb (abs_nonneg _) hE
    rw [he]
    nlinarith
  have hnum : |a * b - z| ≤ E^2 + 3 * E := by
    have he : a * b - z = (a * b - 1) - (z - 1) := by ring
    rw [he]
    exact (abs_sub _ _).trans (by linarith)
  have hzpos : 0 < z := countExtensionWeight_pos q c none
  have hi : z⁻¹ ≤ η⁻¹ := countExtensionWeight_inv_le q c none hη (hq none)
  have he : a * b / z - 1 = (a * b - z) / z := by field_simp
  change |a * b / z - 1| ≤ (E^2 + 3 * E) / η
  rw [he, abs_div, abs_of_pos hzpos, div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul hnum hi (inv_nonneg.mpr hzpos.le) (by positivity)


/-- Common deterministic envelope for all feasible families of star matrices. -/
def countPrivacyWeightErrorBound (d n : ℕ) (η t : ℝ) : ℝ :=
  ((2 * (t + 1) / ((n : ℝ) * η))^2 + 3 * (2 * (t + 1) / ((n : ℝ) * η))) / η +
    ((n + 1 : ℝ)^2 / η + 1) * (2 * (d + 1 : ℝ) * Real.exp (-2 * t^2 / (n : ℝ)))

/-- Central and tail estimates combine into a uniform matrix norm bound for the actual weight error. -/
theorem countPrivacyWeightError_norm_le (q : CategoricalParameter d)
    (J : DatasetCountProfile (Option (Fin d)) n → Matrix (Fin d) (Fin d) ℝ)
    (hJ : ∀ c, J c ∈ categoricalGramRegion d) (hn : 0 < n)
    {η t : ℝ} (hη : 0 < η) (ht : 0 ≤ t) (hq : ∀ a, η ≤ categoricalWeight q.val a)
    (htn : t ≤ (n : ℝ) * η / 2) :
    ‖countPrivacyWeightError q J‖ ≤ countPrivacyWeightErrorBound d n η t := by
  have hB : 0 ≤ countPrivacyWeightErrorBound d n η t := by unfold countPrivacyWeightErrorBound; positivity
  apply (Matrix.norm_le_iff hB).mpr
  intro i j
  let μ := iidCountLaw (categoricalLaw q) n
  let S : Set (DatasetCountProfile (Option (Fin d)) n) := {c | ∀ a, |centeredCountCoordinate q c a| < t}
  let F (c : DatasetCountProfile (Option (Fin d)) n) := (countPrivacyWeight q c i j - 1) * J c i j
  let B := ((2 * (t + 1) / ((n : ℝ) * η))^2 + 3 * (2 * (t + 1) / ((n : ℝ) * η))) / η
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hi : Integrable F μ := ((SimpleFunc.ofFinite F).memLp_of_isFiniteMeasure 1 _).integrable le_rfl
  have hs : MeasurableSet S := (Set.toFinite _).measurableSet
  have hentry (c) : |J c i j| ≤ 1 := by
    exact (Matrix.norm_le_iff (by norm_num : (0 : ℝ) ≤ 1)).mp (categoricalGramRegion_norm_le (hJ c)) i j
  have hglobal (c) : |F c| ≤ (n + 1 : ℝ)^2 / η + 1 := by
    dsimp [F]; rw [abs_mul]
    exact (mul_le_mul (countPrivacyWeight_abs_sub_one_le q c i j hη (hq none)) (hentry c)
      (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
  have hcentral : |∫ c in S, F c ∂μ| ≤ B := by
    have h := norm_integral_le_of_norm_le_const (μ := μ.restrict S) (f := F) (C := B) (by
      filter_upwards [ae_restrict_mem hs] with c hc
      change |F c| ≤ B
      dsimp [F]; rw [abs_mul]
      exact (mul_le_mul (countPrivacyWeight_central_le q c i j hn hη hq
        (fun a => (hc a).le) htn) (hentry c) (abs_nonneg _) hB0).trans_eq (mul_one _))
    rw [Real.norm_eq_abs, measureReal_def, Measure.restrict_apply_univ] at h
    exact h.trans ((mul_le_mul_of_nonneg_left (measureReal_le_one (μ := μ) (s := S)) hB0).trans_eq (mul_one _))
  have htail := iidCountLaw_tail_integral_le (categoricalLaw q) n F
    (C := (n + 1 : ℝ)^2 / η + 1) (by positivity) ht hglobal
  have hcomp : Sᶜ = {c | ∃ a, t ≤ |centeredCountCoordinate q c a|} := by ext c; simp [S]
  have htail' : |∫ c in Sᶜ, F c ∂μ| ≤ ((n + 1 : ℝ)^2 / η + 1) *
      (2 * (d + 1 : ℝ) * Real.exp (-2 * t^2 / (n : ℝ))) := by
    rw [hcomp]
    simpa [centeredCountCoordinate, measureReal_def, categoricalLaw_singleton,
      ENNReal.toReal_ofReal (categoricalWeight_pos q _).le, μ] using htail
  have he : countPrivacyWeightError q J i j = ∫ c, F c ∂μ := by
    rw [integral_fintype hi]
    simp [countPrivacyWeightError, F, μ, smul_eq_mul, measureReal_def, mul_assoc]
  rw [Real.norm_eq_abs, he, ← integral_add_compl hs hi]
  exact (abs_add_le _ _).trans (add_le_add hcentral htail')


/-- Cubic-coordinate expression for the complete privacy weight-error envelope. -/
def countPrivacyCubicBound (d : ℕ) (η x : ℝ) : ℝ :=
  ((2 / η * (x⁻¹ + x⁻¹^3))^2 + 3 * (2 / η * (x⁻¹ + x⁻¹^3))) / η +
    2 * (d + 1 : ℝ) * (η⁻¹ * (x^6 * Real.exp (-2*x)) +
      2 / η * (x^3 * Real.exp (-2*x)) + (η⁻¹ + 1) * Real.exp (-2*x))

/-- Exact change of scale for the entire central and tail envelope. -/
theorem countPrivacyWeightErrorBound_cubic (d n : ℕ) {η x : ℝ} (hη : η ≠ 0)
    (hx : x ≠ 0) (hn : (n : ℝ) = x^3) :
    countPrivacyWeightErrorBound d n η (x^2) = countPrivacyCubicBound d η x := by
  unfold countPrivacyWeightErrorBound countPrivacyCubicBound
  rw [hn]
  have he : -2 * (x^2)^2 / x^3 = -2*x := by field_simp
  rw [he]
  field_simp
  ring

/-- Both central and tail errors vanish in the cubic coordinate. -/
theorem countPrivacyCubicBound_tendsto (d : ℕ) (η : ℝ) :
    Tendsto (countPrivacyCubicBound d η) atTop (𝓝 0) := by
  have hi : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hE := (hi.add (hi.pow 3)).const_mul (2 / η)
  have hcentral := ((hE.pow 2).add (hE.const_mul 3)).div_const η
  have ht (k : ℕ) : Tendsto (fun x : ℝ => x^k * Real.exp (-2*x)) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ) 2 (by norm_num)
  have he : Tendsto (fun x : ℝ => Real.exp (-2*x)) atTop (𝓝 0) := by simpa using ht 0
  have htail := ((((ht 6).const_mul η⁻¹).add ((ht 3).const_mul (2 / η))).add
    (he.const_mul (η⁻¹ + 1))).const_mul (2 * (d + 1 : ℝ))
  convert! hcentral.add htail using 1; simp

/-- The chosen central radius makes the parameter-free weight-error bound tend to zero. -/
theorem countPrivacyWeightErrorBound_tendsto (d : ℕ) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => countPrivacyWeightErrorBound d n η ((countPriorCubicScale n)^2))
      atTop (𝓝 0) := by
  apply ((countPrivacyCubicBound_tendsto d η).comp countPriorCubicScale_tendsto).congr'
  filter_upwards [countPriorCubicScale_eventually hη] with n hn
  exact (countPrivacyWeightErrorBound_cubic d n hη.ne' hn.2.1.ne'
    (countPriorCubicScale_cube n).symm).symm

/-- The explicit weight error vanishes uniformly over the compact interior and all feasible families. -/
theorem countPrivacyWeightError_uniform_on_compact
    (K : Set (CategoricalParameter d)) (hK : IsCompact K) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ q ∈ K,
      ∀ J : DatasetCountProfile (Option (Fin d)) n → Matrix (Fin d) (Fin d) ℝ,
        (∀ c, J c ∈ categoricalGramRegion d) → ‖countPrivacyWeightError q J‖ < ε := by
  obtain ⟨η, hη, _, hq⟩ := categoricalCompact_margin K hK
  intro ε hε
  have he := (countPrivacyWeightErrorBound_tendsto d hη).eventually (eventually_lt_nhds hε)
  have h : ∀ᶠ n : ℕ in atTop, ∀ q ∈ K,
      ∀ J : DatasetCountProfile (Option (Fin d)) n → Matrix (Fin d) (Fin d) ℝ,
        (∀ c, J c ∈ categoricalGramRegion d) → ‖countPrivacyWeightError q J‖ < ε := by
    filter_upwards [he, countPriorCubicScale_eventually hη] with n he hn
    intro q hqK J hJ
    exact (countPrivacyWeightError_norm_le q J hJ hn.1 hη (sq_nonneg _) (hq q hqK) hn.2.2).trans_lt he
  exact eventually_atTop.mp h


/-- The actual privacy Gram is asymptotically 2ρ times the categorical region, uniformly in
all private mechanisms and parameters in a fixed compact interior.
The index n counts background records; the mechanism has n+1 records. -/
theorem countPrivacyGram_uniform_approximation {Y : Type*} [MeasurableSpace Y]
    (K : Set (CategoricalParameter d)) (hK : IsCompact K) (ρ : ℕ → ℝ)
    (hρ : Tendsto ρ atTop (𝓝[>] 0)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      ∀ M : Mechanism (Option (Fin d)) Y (n + 1), IsZCDP M (ρ n) →
      ∀ q ∈ K, ∃ J ∈ categoricalGramRegion d,
        ‖(2 * ρ n)⁻¹ • M.countPrivacyGram q - J‖ < ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := countPrivacyWeightError_uniform_on_compact K hK (ε / 4) (by positivity)
  have hr : Tendsto (fun n => ‖barycentricRemainder (ρ n)‖) atTop (𝓝 0) := by
    simpa using (barycentricRemainder_tendsto.comp hρ).norm
  have hre := hr.eventually (eventually_lt_nhds (show (0 : ℝ) < min (ε / 4) 1 by positivity))
  have hp : ∀ᶠ n in atTop, 0 < ρ n := hρ.eventually self_mem_nhdsWithin
  have h1 : ∀ᶠ n in atTop, ρ n < 1 :=
    (hρ.mono_right nhdsWithin_le_nhds).eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop N, hre, hp, h1] with n hn hr hp h1
  intro M hM q hq
  obtain ⟨F, hF, hbar, hG⟩ := M.countPrivacyGram_weighted_decomposition hp h1.le hM q
  let J : Matrix (Fin d) (Fin d) ℝ := ∑ c, (iidCountLaw (categoricalLaw q) n {c}).toReal • F c
  let R := countPrivacyWeightError q F
  have hR : ‖R‖ < ε / 4 := hN n hn q hq F hF
  have hJ : ‖J‖ ≤ 1 := categoricalGramRegion_norm_le hbar
  refine ⟨J, hbar, ?_⟩
  have hscale : (2 * ρ n)⁻¹ * (2 * ρ n * (1 + barycentricRemainder (ρ n))) =
      1 + barycentricRemainder (ρ n) := by have hp0 := hp.ne'; field_simp
  have he : (2 * ρ n)⁻¹ • M.countPrivacyGram q - J =
      barycentricRemainder (ρ n) • J + (1 + barycentricRemainder (ρ n)) • R := by
    rw [hG, smul_smul, hscale]
    change (1 + barycentricRemainder (ρ n)) • (J + R) - J = _
    rw [smul_add, add_smul, one_smul]
    abel
  rw [he]
  have hrε := (lt_min_iff.mp hr).1
  have hr1 := (lt_min_iff.mp hr).2
  have hb : ‖1 + barycentricRemainder (ρ n)‖ ≤ 2 := by
    have h := norm_add_le (1 : ℝ) (barycentricRemainder (ρ n))
    norm_num only [norm_one] at h
    linarith
  have hleft := mul_le_mul_of_nonneg_left hJ (norm_nonneg (barycentricRemainder (ρ n)))
  have hright := mul_le_mul_of_nonneg_right hb (norm_nonneg R)
  have htri := norm_add_le (barycentricRemainder (ρ n) • J)
    ((1 + barycentricRemainder (ρ n)) • R)
  rw [norm_smul, norm_smul] at htri
  nlinarith

end FormalDP
end

end
