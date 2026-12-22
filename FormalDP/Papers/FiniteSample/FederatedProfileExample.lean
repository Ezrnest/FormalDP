import FormalDP.Papers.FiniteSample.FederatedRate

/-! Sitewise and pooled comparisons give different thresholds under
heterogeneous privacy budgets. -/

noncomputable section
open scoped ENNReal

namespace FormalDP

/-- The pooled comparison sums Fisher and transport contributions before
taking the smaller of the two sums. -/
def federatedPooledRateProfile {ι : Type*} [Fintype ι]
    (b w a : ι → ℝ) (t : ℝ) : ℝ :=
  (∑ i, b i * t ^ 2) + min (∑ i, w i * t ^ 2) (∑ i, a i * t)

/-- Comparing sitewise always gives the tighter release comparison. -/
theorem federatedRateProfile_le_pooled {ι : Type*} [Fintype ι]
    (b w a : ι → ℝ) (t : ℝ) :
    federatedRateProfile b w a t ≤ federatedPooledRateProfile b w a t := by
  rw [federatedRateProfile, Finset.sum_add_distrib, federatedPooledRateProfile]
  exact add_le_add (le_refl _) (le_min
    (Finset.sum_le_sum fun i _ => min_le_left _ _)
    (Finset.sum_le_sum fun i _ => min_le_right _ _))

private theorem forall_le_of_sum_min_eq_left {ι : Type*} [Fintype ι]
    (f g : ι → ℝ) (h : (∑ i, min (f i) (g i)) = ∑ i, f i) :
    ∀ i, f i ≤ g i := by
  intro i
  by_contra! hi
  have hlt : (∑ i, min (f i) (g i)) < ∑ i, f i :=
    Finset.sum_lt_sum (fun j _ => min_le_left _ _)
      ⟨i, Finset.mem_univ _, (min_le_right _ _).trans_lt hi⟩
  exact hlt.ne h

/-- The two orders agree exactly when one branch is no larger at every site. -/
theorem federatedRateProfile_eq_pooled_iff {ι : Type*} [Fintype ι]
    (b w a : ι → ℝ) (t : ℝ) :
    federatedRateProfile b w a t = federatedPooledRateProfile b w a t ↔
      (∀ i, w i * t ^ 2 ≤ a i * t) ∨ (∀ i, a i * t ≤ w i * t ^ 2) := by
  let f (i : ι) := w i * t ^ 2
  let g (i : ι) := a i * t
  rw [federatedRateProfile, Finset.sum_add_distrib, federatedPooledRateProfile]
  constructor
  · intro h
    have he : (∑ i, min (f i) (g i)) = min (∑ i, f i) (∑ i, g i) := add_left_cancel h
    rcases le_total (∑ i, f i) (∑ i, g i) with hfg | hgf
    · exact Or.inl (forall_le_of_sum_min_eq_left f g (he.trans (min_eq_left hfg)))
    · exact Or.inr (forall_le_of_sum_min_eq_left g f (by simpa only [min_comm] using
        (he.trans (min_eq_right hgf))))
  · rintro (h | h)
    · rw [min_eq_left (Finset.sum_le_sum fun i _ => h i)]
      exact congrArg _ (Finset.sum_congr rfl fun i _ => min_eq_left (h i))
    · rw [min_eq_right (Finset.sum_le_sum fun i _ => h i)]
      exact congrArg _ (Finset.sum_congr rfl fun i _ => min_eq_right (h i))

/-- One large site and twice the given number of one-record sites. -/
abbrev FederatedProfileExampleSite (K : ℕ) := Unit ⊕ Fin (2 * K)

instance (K : ℕ) : MeasurableSingletonClass (FederatedProfileExampleSite K) where
  measurableSet_singleton i := by
    cases i with
    | inl i => simpa only [Set.image_singleton] using (measurableSet_singleton i).inl_image
    | inr i => simpa only [Set.image_singleton] using (measurableSet_singleton i).inr_image

def federatedProfileExampleSize (K : ℕ) : FederatedProfileExampleSite K → ℕ
  | .inl _ => K ^ 4
  | .inr _ => 1

def federatedProfileExampleDefect (K : ℕ) : FederatedProfileExampleSite K → ℝ
  | .inl _ => ((K : ℝ) ^ 4)⁻¹
  | .inr _ => 1 / 2

private def exampleFisher (K : ℕ) (i : FederatedProfileExampleSite K) : ℝ :=
  federatedFisherWeight (federatedProfileExampleSize K i) (federatedProfileExampleDefect K i)

private def exampleTransport (K : ℕ) (i : FederatedProfileExampleSite K) : ℝ :=
  federatedTransportWeight (federatedProfileExampleSize K i) (federatedProfileExampleDefect K i)

private theorem exampleMultiplicity_zero (K : ℕ) :
    (fun i => federatedMultiplicativeWeight (federatedProfileExampleSize K i) 0) = 0 := by
  funext i
  simp [federatedMultiplicativeWeight, Real.exp_zero]

private theorem exampleFisher_inl {K : ℕ} (hK : 1 ≤ K) (i : Unit) :
    exampleFisher K (.inl i) = (K : ℝ) ^ 2 := by
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hKpos : (0 : ℝ) < K := zero_lt_one.trans_le hK'
  have hsq : (1 : ℝ) ≤ (K : ℝ) ^ 2 := one_le_pow₀ hK'
  have hK2 : (K : ℝ) ^ 2 ≠ 0 := pow_ne_zero _ hKpos.ne'
  have hK4 : (K : ℝ) ^ 4 ≠ 0 := pow_ne_zero _ hKpos.ne'
  have hmul : ((K : ℝ) ^ 4)⁻¹ * (K : ℝ) ^ 2 = ((K : ℝ) ^ 2)⁻¹ := by
    field_simp
  simp only [exampleFisher, federatedFisherWeight, federatedProfileExampleSize,
    federatedProfileExampleDefect, Nat.cast_pow]
  rw [show (K : ℝ) ^ 4 = ((K : ℝ) ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
  rw [show ((K : ℝ) ^ 2) ^ 2 = (K : ℝ) ^ 4 by ring, hmul,
    min_eq_right (inv_le_one_of_one_le₀ hsq)]
  field_simp

private theorem exampleTransport_inl {K : ℕ} (hK : 0 < K) (i : Unit) :
    exampleTransport K (.inl i) = 1 := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  simp [exampleTransport, federatedTransportWeight, federatedProfileExampleSize,
    federatedProfileExampleDefect, hK'.ne']

private theorem exampleFisher_inr {K : ℕ} (i : Fin (2 * K)) :
    exampleFisher K (.inr i) = 1 / 2 := by
  norm_num [exampleFisher, federatedFisherWeight, federatedProfileExampleSize,
    federatedProfileExampleDefect, min_def]

private theorem exampleTransport_inr {K : ℕ} (i : Fin (2 * K)) :
    exampleTransport K (.inr i) = 1 / 2 := by
  norm_num [exampleTransport, federatedTransportWeight, federatedProfileExampleSize,
    federatedProfileExampleDefect]

private theorem exampleFisher_nonneg {K : ℕ} (hK : 1 ≤ K) (i : FederatedProfileExampleSite K) :
    0 ≤ exampleFisher K i := by
  cases i with
  | inl i => rw [exampleFisher_inl hK]; positivity
  | inr i => rw [exampleFisher_inr]; norm_num

private theorem exampleSize_pos {K : ℕ} (hK : 0 < K) (i : FederatedProfileExampleSite K) :
    0 < federatedProfileExampleSize K i := by
  cases i with
  | inl i => exact pow_pos hK 4
  | inr i => exact Nat.one_pos

private theorem exampleDefect_mem_Icc {K : ℕ} (hK : 1 ≤ K) (i : FederatedProfileExampleSite K) :
    federatedProfileExampleDefect K i ∈ Set.Icc (0 : ℝ) 1 := by
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  cases i with
  | inl i =>
    exact ⟨inv_nonneg.mpr (by positivity), inv_le_one_of_one_le₀ (one_le_pow₀ hK')⟩
  | inr i => constructor <;> norm_num [federatedProfileExampleDefect]

private theorem exampleProfile_eq {K : ℕ} (hK : 1 ≤ K) (t : ℝ) :
    federatedRateProfile 0 (exampleFisher K) (exampleTransport K) t =
      min ((K : ℝ) ^ 2 * t ^ 2) t + (K : ℝ) * min (t ^ 2) t := by
  unfold federatedRateProfile
  rw [Fintype.sum_sum_type]
  simp only [Pi.zero_apply, zero_mul, zero_add, exampleFisher_inl hK,
    exampleTransport_inl (Nat.one_le_iff_ne_zero.mp hK |> Nat.pos_of_ne_zero), one_mul,
    exampleFisher_inr, exampleTransport_inr, Finset.sum_const, Finset.card_univ, Fintype.card_unit,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  rw [← mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  ring

/-- The actual additive profile in the heterogeneous example. -/
theorem federatedProfileExample_profile {K : ℕ} (hK : 1 ≤ K) (t : ℝ) :
    federatedPrivacyProfile (federatedProfileExampleSize K) 0 (federatedProfileExampleDefect K)
      (fun _ => 1) t =
      min ((K : ℝ) ^ 2 * t ^ 2) t + (K : ℝ) * min (t ^ 2) t := by
  simp only [federatedPrivacyProfile, Pi.zero_apply, one_pow, one_mul]
  rw [exampleMultiplicity_zero]
  exact exampleProfile_eq hK t

/-- The capped radius of the sitewise profile at parameter half-width one. -/
def federatedProfileExampleRadius (K : ℕ) : ℝ :=
  federatedCappedRadius 0 (exampleFisher K) (exampleTransport K) 1

private theorem exampleProfile_mono {K : ℕ} (hK : 1 ≤ K) {t u : ℝ}
    (ht : 0 ≤ t) (hu : t ≤ u) :
    federatedRateProfile 0 (exampleFisher K) (exampleTransport K) t ≤
      federatedRateProfile 0 (exampleFisher K) (exampleTransport K) u := by
  rw [exampleProfile_eq hK, exampleProfile_eq hK]
  have hs : t ^ 2 ≤ u ^ 2 := (sq_le_sq₀ ht (ht.trans hu)).2 hu
  have hK' : 0 ≤ (K : ℝ) := by positivity
  exact add_le_add (min_le_min (mul_le_mul_of_nonneg_left hs (sq_nonneg _)) hu)
    (mul_le_mul_of_nonneg_left (min_le_min hs hu) hK')

private theorem exampleRadius_root {K : ℕ} (hK : 2 ≤ K) :
    ∃ r : ℝ, ((K : ℝ) ^ 2)⁻¹ < r ∧ r < 1 ∧ r + (K : ℝ) * r ^ 2 = 1 ∧
      federatedRateThreshold 0 (exampleFisher K) (exampleTransport K) = ENNReal.ofReal r ∧
      federatedProfileExampleRadius K ^ 2 = r ^ 2 := by
  have hK1 : 1 ≤ K := by omega
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hKpos : (0 : ℝ) < K := by positivity
  have hK2 : (4 : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
  have hKsq : (0 : ℝ) < (K : ℝ) ^ 2 := pow_pos hKpos _
  have hKle : (K : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
  let x := ((K : ℝ) ^ 2)⁻¹
  have hx : 0 < x := inv_pos.mpr hKsq
  have hx4 : x ≤ 1 / 4 := by
    simpa [x, one_div] using (inv_le_inv₀ hKsq (by norm_num : (0 : ℝ) < 4)).2 hK2
  have hKx : (K : ℝ) * x ≤ 1 := by
    calc
      _ ≤ (K : ℝ) ^ 2 * x := mul_le_mul_of_nonneg_right hKle hx.le
      _ = 1 := mul_inv_cancel₀ hKsq.ne'
  have hsqx : (K : ℝ) * x ^ 2 ≤ x := by
    calc
      _ = ((K : ℝ) * x) * x := by ring
      _ ≤ x := mul_le_of_le_one_left hx.le hKx
  have hstart : federatedRateProfile 0 (exampleFisher K) (exampleTransport K) x < 1 := by
    rw [exampleProfile_eq hK1]
    have hsmall := mul_le_mul_of_nonneg_left (min_le_left (x ^ 2) x) hKpos.le
    linarith [min_le_right ((K : ℝ) ^ 2 * x ^ 2) x]
  have hend : 1 < federatedRateProfile 0 (exampleFisher K) (exampleTransport K) 1 := by
    rw [exampleProfile_eq hK1]
    have hp : (1 : ℝ) ≤ (K : ℝ) ^ 2 := by linarith
    simp [min_eq_right hp]
    positivity
  obtain ⟨r, hr, hre⟩ := exists_federatedRateProfile_root 0 (exampleFisher K) (exampleTransport K)
    (fun _ => by simp) (exampleFisher_nonneg hK1) (zero_lt_one.trans hend)
  have hxr : x < r := by
    by_contra! h
    have hh := exampleProfile_mono hK1 hr.le h
    linarith
  have hr1 : r < 1 := by
    by_contra! h
    have hh := exampleProfile_mono hK1 zero_le_one h
    linarith
  have hbranch : r ≤ (K : ℝ) ^ 2 * r ^ 2 := by
    have hmul : 1 ≤ (K : ℝ) ^ 2 * r := by
      calc
        _ = (K : ℝ) ^ 2 * x := (mul_inv_cancel₀ hKsq.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hxr.le hKsq.le
    calc
      _ = 1 * r := (one_mul _).symm
      _ ≤ ((K : ℝ) ^ 2 * r) * r := mul_le_mul_of_nonneg_right hmul hr.le
      _ = _ := by ring
  have hrbranch : r ^ 2 ≤ r := by simpa [pow_two] using mul_le_of_le_one_left hr.le hr1.le
  have hroot : r + (K : ℝ) * r ^ 2 = 1 := by
    rwa [exampleProfile_eq hK1, min_eq_right hbranch, min_eq_left hrbranch] at hre
  have hthreshold := federatedRateThreshold_eq_of_root 0 (exampleFisher K) (exampleTransport K)
    (fun _ => by simp) (exampleFisher_nonneg hK1) hr hre
  have hcap := federatedCappedRadius_sq_of_threshold_eq 0 (exampleFisher K) (exampleTransport K)
    hr.le (show (0 : ℝ) ≤ 1 by norm_num) hthreshold
  rw [min_eq_right ((sq_le_sq₀ hr.le zero_le_one).2 hr1.le)] at hcap
  exact ⟨r, hxr, hr1, hroot, hthreshold, hcap⟩

/-- The true sitewise squared threshold is of order the reciprocal of the site count. -/
theorem federatedProfileExample_radius_sq_bounds {K : ℕ} (hK : 2 ≤ K) :
    1 / (2 * (K : ℝ)) ≤ federatedProfileExampleRadius K ^ 2 ∧ federatedProfileExampleRadius K ^ 2 ≤ 1 / (K : ℝ) := by
  obtain ⟨r, hr, _, hre, _, hcap⟩ := exampleRadius_root hK
  have hr' : 0 ≤ r := (inv_nonneg.mpr (sq_nonneg _)).trans hr.le
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hKpos : (0 : ℝ) < K := by positivity
  have hrhalf : r ≤ 1 / 2 := by
    by_contra! h
    have hsq : (1 / 2 : ℝ) ^ 2 ≤ r ^ 2 := (sq_le_sq₀ (by norm_num) hr').2 h.le
    have hmul := mul_le_mul (show (2 : ℝ) ≤ K from hK') hsq (sq_nonneg _) hKpos.le
    linarith
  rw [hcap]
  constructor
  · apply (div_le_iff₀ (by positivity : 0 < 2 * (K : ℝ))).2
    nlinarith
  · apply (le_div_iff₀ hKpos).2
    nlinarith

/-- Pooling adds each set of weights across sites before taking the minimum. -/
def federatedProfileExamplePooledThreshold (K : ℕ) : ℝ≥0∞ :=
  federatedRateThreshold (ι := Unit) 0 (fun _ => ∑ i, exampleFisher K i)
    (fun _ => ∑ i, exampleTransport K i)

private theorem exampleFisher_sum {K : ℕ} (hK : 1 ≤ K) :
    (∑ i, exampleFisher K i) = (K : ℝ) ^ 2 + (K : ℝ) := by
  rw [Fintype.sum_sum_type]
  simp only [exampleFisher_inl hK, exampleFisher_inr, Finset.sum_const, Finset.card_univ,
    Fintype.card_unit, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  ring

private theorem exampleTransport_sum {K : ℕ} (hK : 0 < K) :
    (∑ i, exampleTransport K i) = (K : ℝ) + 1 := by
  rw [Fintype.sum_sum_type]
  simp only [exampleTransport_inl hK, exampleTransport_inr, Finset.sum_const, Finset.card_univ,
    Fintype.card_unit, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- The exact squared threshold after pooling. -/
theorem federatedProfileExample_pooledThreshold_sq {K : ℕ} (hK : 2 ≤ K) :
    (federatedProfileExamplePooledThreshold K).toReal ^ 2 =
      max (((K : ℝ) ^ 2 + (K : ℝ))⁻¹) (((K : ℝ) + 1)⁻¹ ^ 2) := by
  let x := (K : ℝ)
  let q := x ^ 2 + x
  let a := x + 1
  have hx : 0 < x := by
    change (0 : ℝ) < (K : ℝ)
    exact_mod_cast (show 0 < K by omega)
  have hq : 0 < q := by dsimp [q]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hs : 0 < Real.sqrt q := Real.sqrt_pos.2 hq
  have hqa : q ≤ a ^ 2 := by dsimp [q, a]; nlinarith
  have hsa : Real.sqrt q ≤ a := (Real.sqrt_le_left ha.le).2 hqa
  have hlin : 1 ≤ a * (Real.sqrt q)⁻¹ := by
    rw [← div_eq_mul_inv]
    exact (one_le_div hs).2 hsa
  have hquad : q * (Real.sqrt q)⁻¹ ^ 2 = 1 := by
    rw [inv_pow, Real.sq_sqrt hq.le, mul_inv_cancel₀ hq.ne']
  have hT : federatedProfileExamplePooledThreshold K = ENNReal.ofReal (Real.sqrt q)⁻¹ := by
    unfold federatedProfileExamplePooledThreshold
    simp_rw [exampleFisher_sum (show 1 ≤ K by omega), exampleTransport_sum (show 0 < K by omega)]
    apply federatedRateThreshold_eq_of_root 0 (fun _ => q) (fun _ => a) (fun _ => by simp)
      (fun _ => hq.le) (inv_pos.mpr hs)
    simp only [federatedRateProfile, Pi.zero_apply, zero_mul, zero_add, Finset.sum_const,
      Finset.card_univ, Fintype.card_unit, one_nsmul, hquad, min_eq_left hlin]
  rw [hT, ENNReal.toReal_ofReal (inv_nonneg.mpr hs.le), inv_pow, Real.sq_sqrt hq.le]
  change q⁻¹ = max q⁻¹ (a⁻¹ ^ 2)
  rw [inv_pow, max_eq_left ((inv_le_inv₀ (sq_pos_of_pos ha) hq).2 hqa)]

/-- The actual squared threshold is larger by a factor proportional to the
number of sites, compared with the threshold computed after pooling. -/
theorem federatedProfileExample_sitewiseVsPooled {K : ℕ} (hK : 2 ≤ K) :
    let pooled := (federatedProfileExamplePooledThreshold K).toReal ^ 2
    ((K : ℝ) / 2) * pooled ≤ federatedProfileExampleRadius K ^ 2 ∧
      federatedProfileExampleRadius K ^ 2 ≤ (2 * (K : ℝ)) * pooled := by
  dsimp only
  let x := (K : ℝ)
  have hx2 : 2 ≤ x := by
    change (2 : ℝ) ≤ (K : ℝ)
    exact_mod_cast hK
  have hx : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hxq : 0 < x ^ 2 := sq_pos_of_pos hx
  have hxqx : 0 < x ^ 2 + x := by positivity
  have hxa : 0 < (x + 1) ^ 2 := sq_pos_of_pos (by positivity)
  have hl : (2 * x ^ 2)⁻¹ ≤ (federatedProfileExamplePooledThreshold K).toReal ^ 2 := by
    rw [federatedProfileExample_pooledThreshold_sq hK]
    refine le_trans ?_ (le_max_left _ _)
    apply (inv_le_inv₀ (by positivity : 0 < 2 * x ^ 2) hxqx).2
    nlinarith
  have hu : (federatedProfileExamplePooledThreshold K).toReal ^ 2 ≤ (x ^ 2)⁻¹ := by
    rw [federatedProfileExample_pooledThreshold_sq hK, inv_pow]
    refine max_le ((inv_le_inv₀ hxqx hxq).2 ?_) ((inv_le_inv₀ hxa hxq).2 ?_)
    · linarith
    · nlinarith
  obtain ⟨hr1, hr2⟩ := federatedProfileExample_radius_sq_bounds hK
  constructor
  · refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ x / 2)).trans ?_
    rw [show (x / 2) * (x ^ 2)⁻¹ = 1 / (2 * x) by field_simp]
    exact hr1
  · refine hr2.trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2 * x))
    change 1 / x ≤ (2 * x) * (2 * x ^ 2)⁻¹
    field_simp
    rfl

/-- The all-protocol lower bound specialized to the actual record sizes and
privacy budgets of the heterogeneous example. -/
theorem FederatedProtocol.federatedProfileExample_commonMean_lower
    {K : ℕ} (hK : 2 ≤ K)
    {PublicSeed Message : Type*} [MeasurableSpace PublicSeed] [MeasurableSpace Message]
    {PrivateSeed : FederatedProfileExampleSite K → Type*} [∀ i, MeasurableSpace (PrivateSeed i)]
    (P : FederatedProtocol PublicSeed PrivateSeed (fun _ => CentralScalarRecord) Message
        (federatedProfileExampleSize K))
    (hP : P.IsPrivate 0 (federatedProfileExampleDefect K))
    (readout : PublicSeed × (ℕ → FederatedProfileExampleSite K × Message) → ℝ)
    (hr : Measurable readout) :
    ENNReal.ofReal ((1 / (2 * (K : ℝ))) / (4096 * (128 / ((1 / 8 : ℝ) ^ 4)) ^ 2)) ≤
      ⨆ V : FederatedCommonMeanPopulation (federatedProfileExampleSize K) 1,
        P.readoutRisk V.siteLaw readout V.mean := by
  have hl := P.commonMeanRisk_rate_lower hP (exampleSize_pos (show 0 < K by omega))
    (fun _ => by simp) (fun i => (exampleDefect_mem_Icc (show 1 ≤ K by omega) i).1)
    1 (by norm_num) le_rfl readout hr
  simp only [Pi.zero_apply] at hl
  rw [exampleMultiplicity_zero K] at hl
  exact (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    (federatedProfileExample_radius_sq_bounds hK).1 (by positivity))).trans hl

/-- A private one-exchange protocol attains the inverse-site-count risk in the
same heterogeneous example. -/
theorem federatedProfileExample_commonMean_upper :
    ∃ C > (0 : ℝ), ∀ K ≥ 2,
      FederatedParallelAttainable
        (fun V : FederatedCommonMeanPopulation (federatedProfileExampleSize K) 1 => V.siteLaw)
        FederatedCommonMeanPopulation.mean 0 (federatedProfileExampleDefect K) (C / (K : ℝ)) := by
  obtain ⟨C, hC, hu⟩ := federatedCommonMean_rate_upper
  refine ⟨C, hC, fun K hK => ?_⟩
  have h := hu (federatedProfileExampleSize K) 0 (federatedProfileExampleDefect K) 1
    (exampleSize_pos (show 0 < K by omega)) (fun _ => by simp)
    (exampleDefect_mem_Icc (show 1 ≤ K by omega)) zero_le_one le_rfl
  simp only [Pi.zero_apply] at h
  have h' : FederatedParallelAttainable
      (fun V : FederatedCommonMeanPopulation (federatedProfileExampleSize K) 1 => V.siteLaw)
      FederatedCommonMeanPopulation.mean 0 (federatedProfileExampleDefect K)
      (C * federatedProfileExampleRadius K ^ 2) := by
    rwa [exampleMultiplicity_zero K] at h
  apply federatedParallelAttainable_mono _ _ _ _ ?_ h'
  simpa [div_eq_mul_inv] using
    mul_le_mul_of_nonneg_left (federatedProfileExample_radius_sq_bounds hK).2 hC.le

end FormalDP
