import FormalDP.LinearAlgebra.Operators
import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Quantitative Euclidean sphere nets for random operator norm comparisons. -/

noncomputable section
open Set Metric MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace FormalDP

/-- A one-quarter net in the Euclidean unit sphere needs at most 9^d points. -/
theorem exists_euclideanUnitSphere_quarterNet (d : ℕ) (hd : 0 < d) :
    ∃ S : Finset (E d), (∀ x ∈ S, ‖x‖ = 1) ∧
      (∀ x : E d, ‖x‖ = 1 → ∃ y ∈ S, ‖x - y‖ ≤ 1 / 4) ∧ S.card ≤ 9 ^ d := by
  classical
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let U := Metric.sphere (0 : E d) 1
  let e : ℝ≥0 := 1 / 4
  let r : ℝ≥0 := 1 / 8
  have hr : r ≠ 0 := by norm_num [r]
  have he : 2 * r = e := by norm_num [r, e]
  obtain ⟨C, hCU, hCfin, hC⟩ :=
    Metric.exists_finite_isCover_of_isCompact hr (isCompact_sphere (0 : E d) (1 : ℝ))
  have hfin : packingNumber e U ≠ ⊤ := by
    have h := (packingNumber_two_mul_le_externalCoveringNumber (ε := r) (A := U)).trans
      (hC.externalCoveringNumber_le_encard)
    rw [he] at h
    exact ne_of_lt (h.trans_lt (lt_top_iff_ne_top.mpr (Set.Finite.encard_lt_top hCfin).ne))
  let T := maximalSeparatedSet e U
  have hTsub : T ⊆ U := maximalSeparatedSet_subset
  have hTfin : T.Finite := by
    apply Set.encard_ne_top_iff.mp
    change (maximalSeparatedSet e U).encard ≠ ⊤
    rw [encard_maximalSeparatedSet hfin]
    exact hfin
  let S := hTfin.toFinset
  have hST : (↑S : Set (E d)) = T := by simp [S]
  have hsep : Metric.IsSeparated e (↑S : Set (E d)) := by
    rw [hST]
    exact isSeparated_maximalSeparatedSet
  have hs : ∀ x ∈ S, ‖x‖ = 1 := by
    intro x hx
    have hx' : x ∈ T := by rw [← hST]; exact hx
    simpa [U, Metric.mem_sphere, dist_zero_right] using hTsub hx'
  refine ⟨S, hs, ?_, ?_⟩
  · intro x hx
    have hc : Metric.IsCover e U T := isCover_maximalSeparatedSet hfin
    have hxu : x ∈ U := by simpa [U, Metric.mem_sphere, dist_zero_right]
    obtain ⟨y, hyT, hy⟩ := by
      have h := hc.subset_iUnion_closedBall hxu
      simpa only [Set.mem_iUnion, exists_prop, Metric.mem_closedBall] using h
    refine ⟨y, ?_, ?_⟩
    · rw [← hST] at hyT
      exact hyT
    · rw [← dist_eq_norm]
      exact hy
  let B := volume (Metric.ball (0 : E d) 1)
  have hB0 : B ≠ 0 := (Metric.measure_ball_pos volume 0 (by norm_num)).ne'
  have hBtop : B ≠ ⊤ := measure_ball_lt_top.ne
  have hvol (x : E d) {t : ℝ} (ht : 0 ≤ t) :
      volume (Metric.ball x t) = ENNReal.ofReal (t ^ d) * B := by
    rw [Measure.addHaar_ball _ _ ht, finrank_euclideanSpace, Fintype.card_fin]
  have hdis : (↑S : Set (E d)).PairwiseDisjoint (fun x => Metric.ball x (1 / 8)) := by
    intro x hx y hy hxy
    have h : (e : ℝ≥0∞) < edist x y := hsep hx hy hxy
    have hdist : (1 / 4 : ℝ) < dist x y := by
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)] at h
      exact h
    apply ball_disjoint_ball
    linarith
  have hsub : (⋃ x ∈ S, Metric.ball x (1 / 8)) ⊆ Metric.ball (0 : E d) (9 / 8) := by
    intro y hy
    simp only [Set.mem_iUnion, exists_prop] at hy
    obtain ⟨x, hx, hxy⟩ := hy
    have hdist : dist x 0 = 1 := by simpa [dist_zero_right] using hs x hx
    have hxy' : dist y x < 1 / 8 := hxy
    exact calc
      dist y 0 ≤ dist y x + dist x 0 := dist_triangle _ _ _
      _ < 9 / 8 := by linarith
  have hV := measure_mono (μ := volume) hsub
  rw [measure_biUnion_finset hdis (fun _ _ => measurableSet_ball)] at hV
  simp_rw [hvol _ (by norm_num : (0 : ℝ) ≤ 1 / 8), Finset.sum_const, nsmul_eq_mul] at hV
  rw [hvol _ (by norm_num : (0 : ℝ) ≤ 9 / 8), ← mul_assoc] at hV
  have hV' := (ENNReal.mul_le_mul_iff_left hB0 hBtop).mp hV
  have ht : ENNReal.ofReal ((9 / 8 : ℝ) ^ d) ≠ ⊤ := ENNReal.ofReal_ne_top
  have h := ENNReal.toReal_mono ht hV'
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity), div_pow, div_pow] at h
  have h' : (S.card : ℝ) ≤ (9 : ℝ) ^ d := by
    have hq := (div_le_div_iff_of_pos_right (show 0 < (8 : ℝ) ^ d by positivity)).mp (by simpa [div_eq_mul_inv] using h)
    exact hq
  exact_mod_cast h'


/-- One-quarter nets at the source and target determine an operator norm
up to a factor of two through the tested bilinear forms. -/
theorem opNorm_le_twice_of_quarterNets {d m : ℕ} (Z : E d →L[ℝ] E m)
    (S : Finset (E d)) (T : Finset (E m)) {B : ℝ} (hB : 0 ≤ B)
    (hSunit : ∀ x ∈ S, ‖x‖ = 1)
    (hS : ∀ x : E d, ‖x‖ = 1 → ∃ u ∈ S, ‖x - u‖ ≤ 1 / 4)
    (hT : ∀ y : E m, ‖y‖ = 1 → ∃ v ∈ T, ‖y - v‖ ≤ 1 / 4)
    (hinner : ∀ x ∈ S, ∀ y ∈ T, |⟪Z x, y⟫| ≤ B) :
    ‖Z‖ ≤ 2 * B := by
  have hpair (x : E d) (y : E m) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
      ⟪Z x, y⟫ ≤ B + ‖Z‖ / 2 := by
    obtain ⟨u, hu, hxu⟩ := hS x hx
    obtain ⟨v, hv, hyv⟩ := hT y hy
    have h₀ : ⟪Z u, v⟫ ≤ B := (le_abs_self _).trans (hinner _ hu _ hv)
    have h₁ : ⟪Z (x - u), y⟫ ≤ ‖Z‖ / 4 := by
      refine (real_inner_le_norm _ _).trans ?_
      rw [hy, mul_one, show ‖Z‖ / 4 = ‖Z‖ * (1 / 4) by ring]
      exact (Z.le_opNorm _).trans (mul_le_mul_of_nonneg_left hxu (norm_nonneg _))
    have h₂ : ⟪Z u, y - v⟫ ≤ ‖Z‖ / 4 := by
      refine (real_inner_le_norm _ _).trans ?_
      rw [show ‖Z‖ / 4 = ‖Z‖ * (1 / 4) by ring]
      have hz : ‖Z u‖ ≤ ‖Z‖ := by simpa [hSunit _ hu] using Z.le_opNorm u
      exact mul_le_mul hz hyv (norm_nonneg _) (norm_nonneg _)
    have he : ⟪Z x, y⟫ = ⟪Z u, v⟫ + ⟪Z (x - u), y⟫ + ⟪Z u, y - v⟫ := by
      rw [map_sub, inner_sub_left, inner_sub_right]
      ring
    linarith
  have hnorm : ‖Z‖ ≤ B + ‖Z‖ / 2 := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro x hx
    by_cases hzx : Z x = 0
    · simp [hzx]
      positivity
    let y := ‖Z x‖⁻¹ • Z x
    have hpos : 0 < ‖Z x‖ := norm_pos_iff.mpr hzx
    have hy : ‖y‖ = 1 := by
      rw [show y = ‖Z x‖⁻¹ • Z x from rfl, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    have he : ⟪Z x, y⟫ = ‖Z x‖ := by
      rw [show y = ‖Z x‖⁻¹ • Z x from rfl, real_inner_smul_right, real_inner_self_eq_norm_sq, pow_two]
      rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
    rw [← he]
    exact hpair _ _ hx hy
  linarith


private theorem subgaussian_abs_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : Ω → ℝ} {u : ℝ} (hu : 0 ≤ u) (hX : HasSubgaussianMGF X 1 μ) :
    μ {ω | u < |X ω|} ≤ ENNReal.ofReal (2 * Real.exp (-u ^ 2 / 2)) := by
  have hpos (F : Ω → ℝ) (hF : HasSubgaussianMGF F 1 μ) :
      μ {ω | u ≤ F ω} ≤ ENNReal.ofReal (Real.exp (-u ^ 2 / 2)) := by
    have h := hF.measure_ge_le hu
    have he : ∀ s : Set Ω, ENNReal.ofReal (μ.real s) = μ s := fun s =>
      ENNReal.ofReal_toReal (measure_ne_top _ _)
    rw [← he {ω | u ≤ F ω}]
    exact ENNReal.ofReal_le_ofReal (by simpa using h)
  have hsub : {ω | u < |X ω|} ⊆ {ω | u ≤ X ω} ∪ {ω | u ≤ (-X) ω} := by
    intro ω hω
    change u < |X ω| at hω
    by_cases hω0 : 0 ≤ X ω
    · rw [abs_of_nonneg hω0] at hω
      exact Or.inl hω.le
    · rw [abs_of_neg (lt_of_not_ge hω0)] at hω
      exact Or.inr hω.le
  calc
    _ ≤ μ ({ω | u ≤ X ω} ∪ {ω | u ≤ (-X) ω}) := measure_mono hsub
    _ ≤ μ {ω | u ≤ X ω} + μ {ω | u ≤ (-X) ω} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-u ^ 2 / 2)) + ENNReal.ofReal (Real.exp (-u ^ 2 / 2)) :=
      add_le_add (hpos X hX) (hpos (-X) hX.neg)
    _ = _ := by rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, two_mul]

/-- A union bound over two Euclidean nets turns directional sub-Gaussian
tails into a spectral-norm tail bound. -/
theorem euclideanRandomOpNorm_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {d m : ℕ} (hd : 0 < d) (hm : 0 < m) (Z : Ω → (E d →L[ℝ] E m))
    (hZ : ∀ x : E d, ‖x‖ = 1 → ∀ y : E m, ‖y‖ = 1 →
      HasSubgaussianMGF (fun ω => ⟪Z ω x, y⟫) 1 μ) {u : ℝ} (hu : 0 ≤ u) :
    μ {ω | 2 * u < ‖Z ω‖} ≤ ENNReal.ofReal (2 * (9 : ℝ) ^ (d + m) * Real.exp (-u ^ 2 / 2)) := by
  classical
  obtain ⟨S, hSunit, hS, hScard⟩ := exists_euclideanUnitSphere_quarterNet d hd
  obtain ⟨T, hTunit, hT, hTcard⟩ := exists_euclideanUnitSphere_quarterNet m hm
  let A := fun p : E d × E m => {ω | u < |⟪Z ω p.1, p.2⟫|}
  have hsub : {ω | 2 * u < ‖Z ω‖} ⊆ ⋃ p ∈ S ×ˢ T, A p := by
    intro ω hω
    by_contra! hn
    have hp (x : E d) (hx : x ∈ S) (y : E m) (hy : y ∈ T) :
        |⟪Z ω x, y⟫| ≤ u := by
      by_contra! hi
      apply hn
      exact Set.mem_iUnion.2 ⟨(x, y), Set.mem_iUnion.2 ⟨Finset.mem_product.2 ⟨hx, hy⟩, hi⟩⟩
    exact (not_lt.mpr (opNorm_le_twice_of_quarterNets (Z ω) S T hu hSunit hS hT hp)) hω
  have htail (p : E d × E m) (hp : p ∈ S ×ˢ T) :
      μ (A p) ≤ ENNReal.ofReal (2 * Real.exp (-u ^ 2 / 2)) := by
    obtain ⟨hx, hy⟩ := Finset.mem_product.1 hp
    exact subgaussian_abs_tail hu (hZ _ (hSunit _ hx) _ (hTunit _ hy))
  have hc : ((S ×ˢ T).card : ℝ) ≤ (9 : ℝ) ^ (d + m) := by
    rw [Finset.card_product, pow_add]
    exact_mod_cast Nat.mul_le_mul hScard hTcard
  calc
    _ ≤ μ (⋃ p ∈ S ×ˢ T, A p) := measure_mono hsub
    _ ≤ ∑ p ∈ S ×ˢ T, μ (A p) := measure_biUnion_finset_le _ _
    _ ≤ ∑ p ∈ S ×ˢ T, ENNReal.ofReal (2 * Real.exp (-u ^ 2 / 2)) :=
      Finset.sum_le_sum htail
    _ = ENNReal.ofReal (((S ×ˢ T).card : ℝ) * (2 * Real.exp (-u ^ 2 / 2))) := by
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast (S ×ˢ T).card,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ (9 : ℝ) ^ (d + m) * (2 * Real.exp (-u ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
        _ = _ := by ring


/-- The spectral norm has second moment of order the sum of the dimensions
when every normalized bilinear form is sub-Gaussian with parameter one. -/
theorem euclideanRandomOpNorm_secondMoment_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d m : ℕ} (hd : 0 < d) (hm : 0 < m) (Z : Ω → (E d →L[ℝ] E m))
    (hI : Integrable (fun ω => ‖Z ω‖ ^ 2) μ)
    (hZ : ∀ x : E d, ‖x‖ = 1 → ∀ y : E m, ‖y‖ = 1 →
      HasSubgaussianMGF (fun ω => ⟪Z ω x, y⟫) 1 μ) :
    (∫ ω, ‖Z ω‖ ^ 2 ∂μ) ≤ 80 * ((d : ℝ) + m) := by
  let K := 2 * (9 : ℝ) ^ (d + m)
  let L := 8 * Real.log K
  let T := fun t : ℝ => μ.real {ω | t < ‖Z ω‖ ^ 2}
  have hK : 0 < K := by dsimp [K]; positivity
  have hK1 : 1 ≤ K := by
    dsimp [K]
    have h : (1 : ℝ) ≤ (9 : ℝ) ^ (d + m) := one_le_pow₀ (by norm_num)
    linarith
  have hL : 0 ≤ L := by dsimp [L]; exact mul_nonneg (by norm_num) (Real.log_nonneg hK1)
  have hT0 (t : ℝ) : 0 ≤ T t := ENNReal.toReal_nonneg
  have hT1 (t : ℝ) : T t ≤ 1 := by
    have h : μ {ω | t < ‖Z ω‖ ^ 2} ≤ 1 := by
      simpa only [measure_univ] using measure_mono (μ := μ) (Set.subset_univ {ω | t < ‖Z ω‖ ^ 2})
    change (μ {ω | t < ‖Z ω‖ ^ 2}).toReal ≤ 1
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top h
  have hTm : Measurable T := by
    have ha : Antitone (fun t : ℝ => μ {ω | t < ‖Z ω‖ ^ 2}) :=
      fun t u htu => measure_mono (fun ω hω => htu.trans_lt hω)
    exact ha.measurable.ennreal_toReal
  have hTexp (t : ℝ) (ht : 0 ≤ t) : T t ≤ K * Real.exp ((-1 / 8) * t) := by
    let u := Real.sqrt t / 2
    have hu : 0 ≤ u := by dsimp [u]; positivity
    have h2u : 2 * u = Real.sqrt t := by dsimp [u]; ring
    have he : {ω | t < ‖Z ω‖ ^ 2} = {ω | 2 * u < ‖Z ω‖} := by
      ext ω
      change t < ‖Z ω‖ ^ 2 ↔ 2 * u < ‖Z ω‖
      rw [h2u]
      have hh := (Real.sqrt_lt_sqrt_iff ht (y := ‖Z ω‖ ^ 2)).symm
      simpa only [Real.sqrt_sq (norm_nonneg _)] using hh
    have hh := euclideanRandomOpNorm_tail hd hm Z hZ hu
    rw [← he] at hh
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
    rw [ENNReal.toReal_ofReal (by positivity)] at h
    change T t ≤ _ at h
    have hu2 : u ^ 2 = t / 4 := by
      dsimp [u]
      rw [div_pow, Real.sq_sqrt ht]
      norm_num
    rwa [hu2, show -(t / 4) / 2 = (-1 / 8) * t by ring] at h
  have hV : volume (Ioc (0 : ℝ) L) ≠ ⊤ := by simp
  have hIoc : IntegrableOn T (Ioc 0 L) := by
    apply (integrableOn_const (C := (1 : ℝ)) hV).mono' hTm.aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun t => by simpa [Real.norm_eq_abs, abs_of_nonneg (hT0 t)] using hT1 t)
  let F := fun t : ℝ => K * Real.exp ((-1 / 8) * t)
  have hFi : IntegrableOn F (Ioi L) := by
    exact (integrableOn_exp_mul_Ioi (by norm_num : (-1 / 8 : ℝ) < 0) L).const_mul K
  have hT_tail : T ≤ᵐ[(volume : Measure ℝ).restrict (Ioi L)] F := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hTexp t (hL.trans (le_of_lt ht))
  have hIoi : IntegrableOn T (Ioi L) := by
    refine hFi.mono' hTm.aestronglyMeasurable ?_
    filter_upwards [hT_tail] with t ht
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hT0 t)] using ht
  have hU : Ioc 0 L ∪ Ioi L = Ioi (0 : ℝ) := by
    ext t
    simp only [mem_union, mem_Ioc, mem_Ioi]
    constructor
    · rintro (h | h)
      · exact h.1
      · exact hL.trans_lt h
    · intro h
      rcases le_or_gt t L with ht | ht
      · exact Or.inl ⟨h, ht⟩
      · exact Or.inr ht
  have hDis : Disjoint (Ioc 0 L) (Ioi L) := by
    apply Set.disjoint_left.2
    intro t ht ht'
    exact (not_lt.mpr ht.2) ht'
  have hSmall : (∫ t in Ioc 0 L, T t) ≤ L := by
    calc
      _ ≤ ∫ _ in Ioc 0 L, (1 : ℝ) :=
        integral_mono hIoc (integrableOn_const hV) hT1
      _ = _ := by simp [sub_zero, hL]
  have hTail : (∫ t in Ioi L, F t) = 8 := by
    dsimp [F]
    rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num : (-1 / 8 : ℝ) < 0)]
    have he : (-1 / 8 : ℝ) * L = -Real.log K := by dsimp [L]; ring
    rw [he, Real.exp_neg, Real.exp_log hK]
    field_simp
  have hBig : (∫ t in Ioi L, T t) ≤ 8 :=
    (integral_mono_ae hIoi hFi hT_tail).trans_eq hTail
  calc
    _ = ∫ t in Ioi (0 : ℝ), T t :=
      hI.integral_eq_integral_meas_lt (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    _ = (∫ t in Ioc 0 L, T t) + ∫ t in Ioi L, T t := by
      rw [← hU, setIntegral_union hDis measurableSet_Ioi hIoc hIoi]
    _ ≤ L + 8 := add_le_add hSmall hBig
    _ ≤ _ := by
      have hlog₂ := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      have hlog₉ := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 9 by norm_num)
      have hL' : L = 8 * (Real.log 2 + ((d : ℝ) + m) * Real.log 9) := by
        dsimp [L, K]
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Nat.cast_add]
      have hlog := mul_le_mul_of_nonneg_left hlog₉ (by positivity : 0 ≤ (d : ℝ) + m)
      have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
      rw [hL']
      linarith


/-- Independent matrix entries with sub-Gaussian parameter one give the
spectral second-moment bound. The two unit vectors make the sum of squared
coefficients exactly one. -/
theorem euclideanRandomOpNorm_secondMoment_le_of_entries
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d m : ℕ} (hd : 0 < d) (hm : 0 < m) (Z : Ω → (E d →L[ℝ] E m))
    (hI : Integrable (fun ω => ‖Z ω‖ ^ 2) μ)
    (hInd : iIndepFun (fun ij : Fin m × Fin d => fun ω =>
      rectangularOperatorMatrix (Z ω) ij.1 ij.2) μ)
    (hSub : ∀ ij : Fin m × Fin d,
      HasSubgaussianMGF (fun ω => rectangularOperatorMatrix (Z ω) ij.1 ij.2) 1 μ) :
    (∫ ω, ‖Z ω‖ ^ 2 ∂μ) ≤ 80 * ((d : ℝ) + m) := by
  apply euclideanRandomOpNorm_secondMoment_le hd hm Z hI
  intro x hx y hy
  let b := fun ij : Fin m × Fin d => y ij.1 * x ij.2
  let A := fun (ij : Fin m × Fin d) (ω : Ω) => rectangularOperatorMatrix (Z ω) ij.1 ij.2
  let c : Fin m × Fin d → ℝ≥0 := fun ij => ⟨(b ij) ^ 2, sq_nonneg _⟩
  have hBi : iIndepFun (fun ij : Fin m × Fin d => fun ω => b ij * A ij ω) μ :=
    hInd.comp (fun ij t => b ij * t) (fun _ => by fun_prop)
  have hBs (ij : Fin m × Fin d) :
      HasSubgaussianMGF (fun ω => b ij * A ij ω) (c ij) μ := by
    have hb := (hSub ij).const_mul (b ij)
    change HasSubgaussianMGF _ (c ij * 1) μ at hb
    rwa [mul_one] at hb
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun hBi (s := Finset.univ) (fun ij _ => hBs ij)
  have hc : (∑ ij, c ij) = 1 := by
    apply NNReal.eq
    change (((∑ ij, c ij) : ℝ≥0) : ℝ) = 1
    have hcval (ij : Fin m × Fin d) : (c ij : ℝ) = (y ij.1 * x ij.2) ^ 2 := rfl
    rw [NNReal.coe_sum]
    simp only [hcval, mul_pow, Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, ← EuclideanSpace.real_norm_sq_eq, ← EuclideanSpace.real_norm_sq_eq,
      hx, hy]
    norm_num
  have he (ω : Ω) : ⟪Z ω x, y⟫ = ∑ ij, b ij * A ij ω := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i hi
    have he := congrFun (rectangularOperatorMatrix_mulVec (Z ω) x) i
    change (∑ j, A (i, j) ω * x j) = (Z ω x) i at he
    rw [← he, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by dsimp [b]; ring
  change HasSubgaussianMGF (fun ω => ∑ ij, b ij * A ij ω) (∑ ij, c ij) μ at hsum
  rw [hc] at hsum
  simpa only [← he] using hsum

/-- Independent centered rectangular entries confined to intervals of length
two satisfy a spectral-moment bound. -/
theorem euclideanRandomOpNorm_secondMoment_le_of_boundedEntries
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d m : ℕ} (hd : 0 < d) (hm : 0 < m) (Z : Ω → (E d →L[ℝ] E m))
    (hI : Integrable (fun ω => ‖Z ω‖ ^ 2) μ)
    (hInd : iIndepFun (fun ij : Fin m × Fin d => fun ω =>
      rectangularOperatorMatrix (Z ω) ij.1 ij.2) μ)
    (a : Fin m × Fin d → ℝ)
    (hM : ∀ ij : Fin m × Fin d, AEMeasurable (fun ω =>
      rectangularOperatorMatrix (Z ω) ij.1 ij.2) μ)
    (hb : ∀ ij : Fin m × Fin d, ∀ᵐ ω ∂μ,
      rectangularOperatorMatrix (Z ω) ij.1 ij.2 ∈ Icc (a ij) (a ij + 2))
    (hC : ∀ ij : Fin m × Fin d, (∫ ω, rectangularOperatorMatrix (Z ω) ij.1 ij.2 ∂μ) = 0) :
    (∫ ω, ‖Z ω‖ ^ 2 ∂μ) ≤ 80 * ((d : ℝ) + m) := by
  apply euclideanRandomOpNorm_secondMoment_le_of_entries hd hm Z hI hInd
  intro ij
  have h := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (hM ij) (hb ij) (hC ij)
  have ht : ‖(2 : ℝ)‖₊ = 2 := by
    apply NNReal.eq
    change |(2 : ℝ)| = 2
    norm_num
  simpa only [show a ij + 2 - a ij = 2 by ring, ht, div_self (by norm_num : (2 : ℝ≥0) ≠ 0),
    one_pow] using h

end FormalDP
