import FormalDP.Statistics.Models.PoissonMean
import FormalDP.Statistics.Models.PoissonClipping
import FormalDP.Papers.PreciseEfficiency.Reductions.Scalar.Clipping
import FormalDP.Papers.PreciseEfficiency.Efficiency.Local
import FormalDP.Papers.PreciseEfficiency.Efficiency.Compact.Minimax

/-!
# Poisson mean efficiency constants

The privacy and sampling endpoints of `eq:trans-poisson-regime-limits`,
for the actual Poisson score, plus the unique tail-balance thresholds and
the actual clipped optimizer, exact transition constant and both root-defined
endpoint limits. The actual DQM/C1 model instantiates the local minimax
theorem at every privacy share on the original admissible affine windows,
and the relative and absolute minimax limits on regular positive-domain compact sets.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal RealInnerProductSpace Topology
namespace FormalDP

/-- Exact privacy endpoint, with no exclusion of integer means. -/
theorem poissonMean_privateConstant {r : ℝ≥0} (hr : 0 < r) :
    privateEfficiencyConstant (poissonMeanScore r) (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      ENNReal.ofReal (1/(2*((poissonMeasure r).real {⌊(r : ℝ)⌋₊})^2)) := by
  apply scalar_privateConstant_of_absMean _ (poissonMeasure_real_singleton_pos _ hr).ne'
  simp_rw [poissonMeanScore_apply]
  rw [poissonMeanScoreValue_absMean hr, abs_of_pos (poissonMeasure_real_singleton_pos _ hr)]

/- The generic one-dimensional information-region formula specializes to the
actual Poisson score, with the singleton mass appearing as the endpoint. -/
theorem poissonMean_diameterMatrixInformationRegion_iff {r : ℝ≥0} (hr : 0 < r)
    (J : Matrix (Fin 1) (Fin 1) ℝ) :
    J ∈ diameterMatrixInformationRegion (poissonMeanScore r) ↔
      J 0 0 ∈ Set.Icc (0 : ℝ) (((poissonMeasure r).real {⌊(r : ℝ)⌋₊}) ^ 2) := by
  rw [oneDimensional_diameterInformationRegion_iff]
  simp_rw [poissonMeanScore_apply]
  rw [poissonMeanScoreValue_absMean hr]
  ring_nf

/-- Privacy endpoint in the same unified normalization as the sampling endpoint. -/
theorem poissonMean_unifiedConstant_zero {r : ℝ≥0} (hr : 0 < r) :
    unifiedEfficiencyConstant (poissonMeanScore r) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1) =
      ENNReal.ofReal (1/(2*((poissonMeasure r).real {⌊(r : ℝ)⌋₊})^2)) := by
  rw [unifiedEfficiencyConstant_zero, poissonMean_privateConstant hr]

/-- Exact sampling endpoint, the inverse Fisher information ν. -/
theorem poissonMean_samplingConstant {r : ℝ≥0} (hr : 0 < r) :
    unifiedEfficiencyConstant (poissonMeanScore r) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1) = ENNReal.ofReal (r : ℝ) := by
  rw [unifiedEfficiencyConstant_one_eq_finite_fisher _ Matrix.PosSemidef.one
    (poissonMeanScore_fisher_posDef hr), poissonMeanScore_fisher hr, map_smul]
  have hi : operatorMatrix 1 (ContinuousLinearMap.id ℝ (E 1)) = 1 := LinearMap.toMatrix_id _
  rw [hi, finiteInverseLoss_smul_information _ Matrix.PosDef.one
    (inv_pos.mpr (by exact_mod_cast hr))]
  simp [finiteInverseLoss]

/-- Eliminate the upper threshold using the scale equation. The resulting
continuous scalar balance has a unique root in (0,ν). -/
theorem poissonMean_existsUnique_lowerThreshold {r : ℝ≥0} (hr : 0 < r)
    {lam : ℝ} (hlam : 0 < lam) :
    ∃! a : ℝ, a ∈ Set.Ioo 0 (r : ℝ) ∧
      poissonLowerTail r a = poissonUpperTail r (a+2*lam*poissonLowerTail r a) := by
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  let B := fun a => a+2*lam*poissonLowerTail r a
  let F := fun a => poissonUpperTail r (B a)-poissonLowerTail r a
  have hB : Continuous B := continuous_id.add (continuous_const.mul (continuous_poissonLowerTail r))
  have hF : Continuous F := ((continuous_poissonUpperTail r).comp hB).sub (continuous_poissonLowerTail r)
  have hF0 : F 0 = r := by simp [F, B, poissonLowerTail_zero, poissonUpperTail_zero]
  have hq : 0 < poissonLowerTail r r := by
    have hh := poissonLowerTail_strictMonoOn hr (by simp : (0 : ℝ) ∈ Set.Ici 0)
      (show (r : ℝ) ∈ Set.Ici 0 from hr'.le) hr'
    rwa [poissonLowerTail_zero] at hh
  have hFr : F r < 0 := by
    have hb : (r : ℝ) < B r := by dsimp [B]; nlinarith
    have hh := poissonUpperTail_strictAnti hr hb
    have he : poissonLowerTail r r = poissonUpperTail r r := by
      rw [poissonLowerTail_eq_upper_add, add_sub_cancel_right]
    dsimp [F]
    rw [he]
    exact sub_neg.mpr hh
  have hanti : StrictAntiOn F (Set.Ici 0) := by
    intro a ha b hb hab
    have hL := poissonLowerTail_strictMonoOn hr ha hb hab
    have hB' : B a < B b := by dsimp [B]; nlinarith
    have hU := poissonUpperTail_strictAnti hr hB'
    dsimp [F]
    linarith
  obtain ⟨a, ha, he⟩ := intermediate_value_Icc' hr'.le hF.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (F r) (F 0) from ⟨hFr.le, by rw [hF0]; exact hr'.le⟩)
  have ha0 : 0 < a := by
    apply lt_of_le_of_ne ha.1
    intro h
    subst a
    rw [hF0] at he
    exact hr'.ne' he
  have har : a < (r : ℝ) := by
    apply lt_of_le_of_ne ha.2
    intro h
    subst a
    exact hFr.ne he
  have hbal : poissonLowerTail r a = poissonUpperTail r (B a) := (sub_eq_zero.mp he).symm
  refine ⟨a, ⟨⟨ha0, har⟩, hbal⟩, ?_⟩
  intro c hc
  apply hanti.injOn hc.1.1.le ha0.le
  change poissonUpperTail r (B c)-poissonLowerTail r c = F a
  rw [← hc.2, sub_self, he]

/-- `eq:trans-poisson-tail-balance`: unique actual lower and upper thresholds,
with all strict endpoint conditions retained. -/
theorem poissonMean_existsUnique_thresholds {r : ℝ≥0} (hr : 0 < r)
    {lam : ℝ} (hlam : 0 < lam) :
    ∃! ab : ℝ × ℝ, 0 < ab.1 ∧ ab.1 < (r : ℝ) ∧ (r : ℝ) < ab.2 ∧
      poissonLowerTail r ab.1 = poissonUpperTail r ab.2 ∧
      ab.2-ab.1 = 2*lam*poissonLowerTail r ab.1 := by
  obtain ⟨a, ha, huniq⟩ := poissonMean_existsUnique_lowerThreshold hr hlam
  let b := a+2*lam*poissonLowerTail r a
  have hbr : (r : ℝ) < b := by
    have hL := poissonLowerTail_strictMonoOn hr ha.1.1.le
      (show (r : ℝ) ∈ Set.Ici 0 from r.coe_nonneg) ha.1.2
    rw [poissonLowerTail_eq_upper_add r r, add_sub_cancel_right, ha.2] at hL
    by_contra h
    have hU := (poissonUpperTail_strictAnti hr).antitone (le_of_not_gt h)
    exact (not_lt_of_ge hU) hL
  refine ⟨(a,b), ⟨ha.1.1, ha.1.2, hbr, ha.2, ?_⟩, ?_⟩
  · dsimp [b]; ring
  · intro cd hc
    have hb : cd.2 = cd.1+2*lam*poissonLowerTail r cd.1 := by linarith [hc.2.2.2.2]
    have hca : cd.1 = a := huniq cd.1 ⟨⟨hc.1,hc.2.1⟩, by rw [← hb]; exact hc.2.2.2.1⟩
    apply Prod.ext
    · exact hca
    · rw [hb, hca]

/-- The unique threshold solution determines an interior common tail mass,
without an auxiliary inverse-function choice. -/
theorem poissonMean_existsUnique_tailMass {r : ℝ≥0} (hr : 0 < r)
    {lam : ℝ} (hlam : 0 < lam) :
    ∃! q : ℝ, q ∈ Set.Ioo 0 ((r : ℝ)*(poissonMeasure r).real {⌊(r : ℝ)⌋₊}) ∧
      ∃ a b : ℝ, 0 < a ∧ a < (r : ℝ) ∧ (r : ℝ) < b ∧
        poissonLowerTail r a = q ∧ poissonUpperTail r b = q ∧ b-a = 2*lam*q := by
  obtain ⟨ab, hab, huniq⟩ := poissonMean_existsUnique_thresholds hr hlam
  let q := poissonLowerTail r ab.1
  have hq0 : 0 < q := by
    have hh := poissonLowerTail_strictMonoOn hr (by simp : (0 : ℝ) ∈ Set.Ici 0)
      hab.1.le hab.1
    rwa [poissonLowerTail_zero] at hh
  have hqr : q < (r : ℝ)*(poissonMeasure r).real {⌊(r : ℝ)⌋₊} := by
    have hh := poissonLowerTail_strictMonoOn hr hab.1.le r.coe_nonneg hab.2.1
    rwa [poissonLowerTail_mean] at hh
  refine ⟨q, ⟨⟨hq0,hqr⟩, ab.1, ab.2, hab.1, hab.2.1, hab.2.2.1, rfl,
    hab.2.2.2.1.symm, hab.2.2.2.2⟩, ?_⟩
  rintro q' ⟨_, a, b, ha, har, hbr, hL, hU, hw⟩
  have he : (a,b) = ab := huniq (a,b) ⟨ha,har,hbr,hL.trans hU.symm, by rw [hL]; exact hw⟩
  have he1 : a = ab.1 := congrArg Prod.fst he
  rw [← hL, he1]

/-- The actual diameter-one count statistic in `eq:trans-poisson-stat`. -/
def poissonClippedStatistic (a b : ℝ) (hab : a < b) : UnitDiameterStatistic ℕ ℝ :=
  (clippedAffineStatistic a b hab).comap (fun n : ℕ => (n : ℝ)) (by fun_prop)

/-- Actual mean discrete derivative of the unnormalized clipped count. -/
def poissonClippedIncrement (r : ℝ≥0) (a b : ℝ) : ℝ :=
  ∫ n, poissonClippedCount a b (n+1)-poissonClippedCount a b n ∂poissonMeasure r

theorem poissonClippedStatistic_covariance {r : ℝ≥0} (hr : 0 < r)
    {a b : ℝ} (hab : a < b) :
    (∫ n, poissonMeanScoreValue r n*(poissonClippedStatistic a b hab).toFun n ∂poissonMeasure r) =
      poissonClippedIncrement r a b/(b-a) := by
  change (∫ n, poissonMeanScoreValue r n*(poissonClippedCount a b n/(b-a)) ∂poissonMeasure r) = _
  simp_rw [← mul_div_assoc]
  rw [integral_div, poissonMeanScoreValue_stein hr
    ((poissonClippedCount_memLp r hab.le).integrable (by norm_num))
    (poissonClippedCount_shift_integrable r hab.le)]
  rfl

/-- Positive tail balance forces a positive actual score covariance. -/
theorem poissonClippedIncrement_pos {r : ℝ≥0} (hr : 0 < r) {a b q : ℝ}
    (hab : a < b) (hq : 0 < q) (hL : poissonLowerTail r a = q)
    (hU : poissonUpperTail r b = q) : 0 < poissonClippedIncrement r a b := by
  have hh := poissonClippedCount_variance_balance r hab.le hL hU
  have hv := variance_nonneg (poissonClippedCount a b) (poissonMeasure r)
  have hp := mul_pos (sub_pos.mpr hab) hq
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  dsimp [poissonClippedIncrement]
  nlinarith

/-- The balanced candidate has precisely βν/D as its unified variance quotient.
The comparison with all competitors and actual constant are proved below. -/
theorem poissonClippedStatistic_objective {r : ℝ≥0} (hr : 0 < r) {a b q lam : ℝ}
    (hab : a < b) (hq : 0 < q) (hlam : 0 < lam)
    (hL : poissonLowerTail r a = q) (hU : poissonUpperTail r b = q)
    (hw : b-a = 2*lam*q) :
    scalarVarianceObjective (poissonMeasure r) (poissonMeanScoreValue r)
      (poissonClippedStatistic a b hab).toFun (lam/(1+lam)) =
      (lam/(1+lam))*(r : ℝ)/poissonClippedIncrement r a b := by
  have hD := poissonClippedIncrement_pos hr hab hq hL hU
  have hbal := poissonClippedCount_variance_balance r hab.le hL hU
  change (r : ℝ)*poissonClippedIncrement r a b-
    variance (poissonClippedCount a b) (poissonMeasure r) = (b-a)*q at hbal
  have hv : variance (poissonClippedStatistic a b hab).toFun (poissonMeasure r) =
      variance (poissonClippedCount a b) (poissonMeasure r)*(b-a)⁻¹^2 := by
    change variance (fun n => poissonClippedCount a b n/(b-a)) (poissonMeasure r) = _
    simp only [div_eq_mul_inv]
    exact variance_mul_const _ _ _
  unfold scalarVarianceObjective
  rw [poissonClippedStatistic_covariance hr hab, hv]
  have hw0 : b-a ≠ 0 := (sub_pos.mpr hab).ne'
  have hl0 : 1+lam ≠ 0 := by positivity
  field_simp
  nlinarith [sq_nonneg (b-a)]

/-- The balanced Poisson clipping quotient bounds every unit-interval
competitor with positive score covariance. -/
theorem poissonClippedStatistic_le_unitInterval {r : ℝ≥0} (hr : 0 < r)
    {a b q lam : ℝ} (hab : a < b) (hq : 0 < q) (hlam : 0 < lam)
    (hL : poissonLowerTail r a = q) (hU : poissonUpperTail r b = q)
    (hw : b-a = 2*lam*q) (Φ : UnitDiameterStatistic ℕ ℝ)
    (hΦ : ∀ n, 0 ≤ Φ.toFun n ∧ Φ.toFun n ≤ 1)
    (hA : 0 < ∫ n, poissonMeanScoreValue r n*Φ.toFun n ∂poissonMeasure r) :
    (lam/(1+lam))*(r : ℝ)/poissonClippedIncrement r a b ≤
      scalarVarianceObjective (poissonMeasure r) (poissonMeanScoreValue r) Φ.toFun (lam/(1+lam)) := by
  let G := poissonClippedCount a b
  let w := b-a
  let A := ∫ n, poissonMeanScoreValue r n*Φ.toFun n ∂poissonMeasure r
  let V := variance G (poissonMeasure r)
  let v := variance Φ.toFun (poissonMeasure r)
  let T := covariance G Φ.toFun (poissonMeasure r)
  let D := poissonClippedIncrement r a b
  let beta := lam/(1+lam)
  have hwpos : 0 < w := sub_pos.mpr hab
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hD : 0 < D := poissonClippedIncrement_pos hr hab hq hL hU
  have hbeta : 0 < beta := div_pos hlam (by positivity)
  have hpair : (r : ℝ)*A ≤ T+q := by
    have hh := poissonClippedCount_pairing_le r hab.le hL hU (Φ.memLp (poissonMeasure r) 2) hΦ
    have he : (∫ n : ℕ, ((n : ℝ)-(r : ℝ))*Φ.toFun n ∂poissonMeasure r) = (r : ℝ)*A := by
      dsimp [A]
      rw [← integral_const_mul]
      congr 1
      funext n
      unfold poissonMeanScoreValue
      field_simp
    rwa [he] at hh
  have hcv : covariance (poissonClippedStatistic a b hab).toFun Φ.toFun (poissonMeasure r) = T/w :=
    covariance_fun_div_left w
  have hv : variance (poissonClippedStatistic a b hab).toFun (poissonMeasure r) = V/w^2 := by
    change variance (fun n => G n/w) (poissonMeasure r) = _
    simp only [div_eq_mul_inv, variance_mul_const, inv_pow]
    rfl
  have hcs := covariance_add_sq_le ((poissonClippedStatistic a b hab).memLp (poissonMeasure r) 2)
    (Φ.memLp (poissonMeasure r) 2) (div_pos hq hwpos)
  rw [hcv, hv] at hcs
  change (T/w+q/w)^2 ≤ (V/w^2+q/w)*(v+q/w) at hcs
  have hnorm : (T+q)^2/w^2 ≤ ((V+w*q)*(v+q/w))/w^2 := by
    convert! hcs using 1 <;> field_simp
  have hcs' : (T+q)^2 ≤ (V+w*q)*(v+q/w) :=
    (div_le_div_iff_of_pos_right (sq_pos_of_pos hwpos)).mp hnorm
  have hsq : ((r : ℝ)*A)^2 ≤ (T+q)^2 :=
    pow_le_pow_left₀ (mul_pos hr' hA).le hpair 2
  have hbal : V+w*q = (r : ℝ)*D := by
    have hh := poissonClippedCount_variance_balance r hab.le hL hU
    change (r : ℝ)*D-V = w*q at hh
    linarith
  rw [hbal] at hcs'
  have hbound : (r : ℝ)*A^2 ≤ D*(v+q/w) := by
    apply (mul_le_mul_iff_right₀ hr').mp
    convert! hsq.trans hcs' using 1 <;> ring
  have hnoise : (1-beta)/2 = beta*(q/w) := by
    dsimp [beta, w]
    rw [hw]
    field_simp
    ring
  change beta*(r : ℝ)/D ≤ (beta*v+(1-beta)/2)/A^2
  apply (div_le_div_iff₀ hD (sq_pos_of_pos hA)).mpr
  calc
    beta*(r : ℝ)*A^2 = beta*((r : ℝ)*A^2) := by ring
    _ ≤ beta*(D*(v+q/w)) := mul_le_mul_of_nonneg_left hbound hbeta.le
    _ = (beta*v+(1-beta)/2)*D := by rw [hnoise]; ring

/-- Global scalar optimality: translation and reflection cover every
admissible statistic, including negative nonzero score covariance. -/
theorem poissonClippedStatistic_objective_le {r : ℝ≥0} (hr : 0 < r)
    {a b q lam : ℝ} (hab : a < b) (hq : 0 < q) (hlam : 0 < lam)
    (hL : poissonLowerTail r a = q) (hU : poissonUpperTail r b = q)
    (hw : b-a = 2*lam*q) (Φ : UnitDiameterStatistic ℕ ℝ)
    (hA : (∫ n, poissonMeanScoreValue r n*Φ.toFun n ∂poissonMeasure r) ≠ 0) :
    scalarVarianceObjective (poissonMeasure r) (poissonMeanScoreValue r)
      (poissonClippedStatistic a b hab).toFun (lam/(1+lam)) ≤
      scalarVarianceObjective (poissonMeasure r) (poissonMeanScoreValue r) Φ.toFun (lam/(1+lam)) := by
  obtain ⟨Ψ, hΨ, hpos, he⟩ := exists_positive_unitInterval_statistic (poissonMeanScoreValue r)
    (poissonMeanScoreValue_memLp r) (poissonMeanScoreValue_centered r) Φ hA
  rw [poissonClippedStatistic_objective hr hab hq hlam hL hU hw, ← he]
  exact poissonClippedStatistic_le_unitInterval hr hab hq hlam hL hU hw Ψ hΨ hpos

/-- The measurable directional representative preserves the actual Poisson
score pairing, for every test function. -/
theorem poissonMean_directional_pairing (r : ℝ≥0) (f : ℕ → ℝ) :
    (∫ n, measurableDirectionalScore (poissonMeanScore r)
      (EuclideanSpace.basisFun (Fin 1) ℝ 0) n*f n ∂poissonMeasure r) =
      ∫ n, poissonMeanScoreValue r n*f n ∂poissonMeasure r := by
  apply integral_congr_ae
  filter_upwards [directionalScore_ae_eq (poissonMeanScore r)
    (EuclideanSpace.basisFun (Fin 1) ℝ 0)] with n hn
  rw [← hn]
  simp [poissonMeanScore, inner_smul_left, EuclideanSpace.basisFun_apply]

/-- `eq:trans-poisson-constant`: the balanced candidate's quotient equals
the genuine unified constant, with the full admissible information region. -/
theorem poissonMean_unifiedConstant {r : ℝ≥0} (hr : 0 < r) {a b q lam : ℝ}
    (hab : a < b) (hq : 0 < q) (hlam : 0 < lam)
    (hL : poissonLowerTail r a = q) (hU : poissonUpperTail r b = q)
    (hw : b-a = 2*lam*q) :
    unifiedEfficiencyConstant (poissonMeanScore r) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (show lam/(1+lam) ∈ Set.Icc 0 1 from
        ⟨(div_pos hlam (by positivity)).le, (div_le_one (by positivity)).mpr (by linarith)⟩) =
      ENNReal.ofReal ((lam/(1+lam))*(r : ℝ)/poissonClippedIncrement r a b) := by
  have hb0 : 0 ≤ lam/(1+lam) := (div_pos hlam (by positivity)).le
  have hb1 : lam/(1+lam) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hD := poissonClippedIncrement_pos hr hab hq hL hU
  have hA : (∫ n, poissonMeanScoreValue r n*(poissonClippedStatistic a b hab).toFun n ∂poissonMeasure r) ≠ 0 := by
    rw [poissonClippedStatistic_covariance hr hab]
    exact (div_pos hD (sub_pos.mpr hab)).ne'
  have ho (Φ : UnitDiameterStatistic ℕ ℝ) :
      scalarVarianceObjective (poissonMeasure r)
        (measurableDirectionalScore (poissonMeanScore r) (EuclideanSpace.basisFun (Fin 1) ℝ 0))
        Φ.toFun (lam/(1+lam)) =
      scalarVarianceObjective (poissonMeasure r) (poissonMeanScoreValue r) Φ.toFun (lam/(1+lam)) := by
    unfold scalarVarianceObjective
    rw [poissonMean_directional_pairing]
  rw [scalar_unifiedConstant_eq_iInf _ (poissonMeanScore_fisher_posDef hr) hb0 hb1]
  simp_rw [poissonMean_directional_pairing, ho]
  apply le_antisymm
  · apply iInf_le_of_le (poissonClippedStatistic a b hab)
    apply iInf_le_of_le hA
    exact le_of_eq (congrArg ENNReal.ofReal (poissonClippedStatistic_objective hr hab hq hlam hL hU hw))
  · apply le_iInf
    intro Φ
    apply le_iInf
    intro hc
    apply ENNReal.ofReal_le_ofReal
    rw [← poissonClippedStatistic_objective hr hab hq hlam hL hU hw]
    exact poissonClippedStatistic_objective_le hr hab hq hlam hL hU hw Φ hc

/-- The same actual count statistic attains the full unified information
constant, not only a scalar restricted optimization problem. -/
theorem poissonClippedStatistic_optimal {r : ℝ≥0} (hr : 0 < r) {a b q lam : ℝ}
    (hab : a < b) (hq : 0 < q) (hlam : 0 < lam)
    (hL : poissonLowerTail r a = q) (hU : poissonUpperTail r b = q)
    (hw : b-a = 2*lam*q) :
    let hbeta : lam/(1+lam) ∈ Set.Icc 0 1 :=
      ⟨(div_pos hlam (by positivity)).le, (div_le_one (by positivity)).mpr (by linarith)⟩
    extendedInverseLoss (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (unifiedStatisticInformation (poissonMeanScore r) (poissonClippedStatistic a b hab).euclidean hbeta) =
      unifiedEfficiencyConstant (poissonMeanScore r) (1 : Matrix (Fin 1) (Fin 1) ℝ) hbeta := by
  dsimp only
  have hb0 : 0 ≤ lam/(1+lam) := (div_pos hlam (by positivity)).le
  have hb1 : lam/(1+lam) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hD := poissonClippedIncrement_pos hr hab hq hL hU
  have hA : (∫ n, measurableDirectionalScore (poissonMeanScore r)
      (EuclideanSpace.basisFun (Fin 1) ℝ 0) n*(poissonClippedStatistic a b hab).toFun n ∂poissonMeasure r) ≠ 0 := by
    rw [poissonMean_directional_pairing, poissonClippedStatistic_covariance hr hab]
    exact (div_pos hD (sub_pos.mpr hab)).ne'
  obtain ⟨_, hle⟩ := scalarEuclidean_loss_le_objective (poissonMeanScore r)
    (poissonClippedStatistic a b hab) hb0 hb1 hA
  apply le_antisymm
  · rw [poissonMean_unifiedConstant hr hab hq hlam hL hU hw]
    have he : scalarVarianceObjective (poissonMeasure r)
        (measurableDirectionalScore (poissonMeanScore r) (EuclideanSpace.basisFun (Fin 1) ℝ 0))
        (poissonClippedStatistic a b hab).toFun (lam/(1+lam)) =
        (lam/(1+lam))*(r : ℝ)/poissonClippedIncrement r a b := by
      unfold scalarVarianceObjective
      rw [poissonMean_directional_pairing]
      exact poissonClippedStatistic_objective hr hab hq hlam hL hU hw
    rw [he] at hle
    exact hle
  · exact iInf_le (fun K : unifiedInformationRegion (poissonMeanScore r) ⟨hb0,hb1.le⟩ =>
      extendedInverseLoss (1 : Matrix (Fin 1) (Fin 1) ℝ) K.val)
      ⟨_, subset_closure ⟨_, (poissonClippedStatistic a b hab).euclidean, rfl⟩⟩

/-- Full transition optimization from ν>0 and λ>0 alone: actual thresholds,
positive increment, exact constant, and attaining diameter-one statistic. -/
theorem poissonMean_exists_clipped_optimum {r : ℝ≥0} (hr : 0 < r)
    {lam : ℝ} (hlam : 0 < lam) :
    let hbeta : lam/(1+lam) ∈ Set.Icc 0 1 :=
      ⟨(div_pos hlam (by positivity)).le, (div_le_one (by positivity)).mpr (by linarith)⟩
    ∃ (a b : ℝ) (hab : a < b), 0 < a ∧ a < (r : ℝ) ∧ (r : ℝ) < b ∧
      poissonLowerTail r a = poissonUpperTail r b ∧
      b-a = 2*lam*poissonLowerTail r a ∧
      0 < poissonClippedIncrement r a b ∧
      unifiedEfficiencyConstant (poissonMeanScore r) (1 : Matrix (Fin 1) (Fin 1) ℝ) hbeta =
        ENNReal.ofReal ((lam/(1+lam))*(r : ℝ)/poissonClippedIncrement r a b) ∧
      extendedInverseLoss (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (unifiedStatisticInformation (poissonMeanScore r) (poissonClippedStatistic a b hab).euclidean hbeta) =
        unifiedEfficiencyConstant (poissonMeanScore r) (1 : Matrix (Fin 1) (Fin 1) ℝ) hbeta := by
  dsimp only
  obtain ⟨q, ⟨hq, a, b, ha, har, hbr, hL, hU, hw⟩, _⟩ := poissonMean_existsUnique_tailMass hr hlam
  have hab : a < b := har.trans hbr
  refine ⟨a,b,hab,ha,har,hbr,hL.trans hU.symm,?_,
    poissonClippedIncrement_pos hr hab hq.1 hL hU,
    poissonMean_unifiedConstant hr hab hq.1 hlam hL hU hw,
    poissonClippedStatistic_optimal hr hab hq.1 hlam hL hU hw⟩
  rwa [hL]

/-- The n and τ normalizations of the same genuine unified constant. -/
theorem poissonMean_constant_normalizations {r : ℝ≥0} (hr : 0 < r) {a b q lam : ℝ}
    (hab : a < b) (hq : 0 < q) (hlam : 0 < lam)
    (hL : poissonLowerTail r a = q) (hU : poissonUpperTail r b = q)
    (hw : b-a = 2*lam*q) :
    let hbeta : lam/(1+lam) ∈ Set.Icc 0 1 :=
      ⟨(div_pos hlam (by positivity)).le, (div_le_one (by positivity)).mpr (by linarith)⟩
    let C := (unifiedEfficiencyConstant (poissonMeanScore r)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) hbeta).toReal
    C/(lam/(1+lam)) = (r : ℝ)/poissonClippedIncrement r a b ∧
      (1+lam)*C = lam*(r : ℝ)/poissonClippedIncrement r a b := by
  dsimp only
  rw [poissonMean_unifiedConstant hr hab hq hlam hL hU hw]
  have hD := poissonClippedIncrement_pos hr hab hq hL hU
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  rw [ENNReal.toReal_ofReal (by positivity)]
  constructor <;> field_simp

/-- In the privacy regime both optimal thresholds collapse to the mean.
The width is bounded by 2λ times the fixed central tail mass. -/
theorem poissonMean_thresholds_tendsto_private {r : ℝ≥0} (hr : 0 < r)
    (lam a b : ℕ → ℝ) (hlam : ∀ n, 0 < lam n)
    (ha : ∀ n, 0 < a n ∧ a n < (r : ℝ)) (hb : ∀ n, (r : ℝ) < b n)
    (hw : ∀ n, b n-a n = 2*lam n*poissonLowerTail r (a n))
    (hlim : Tendsto lam atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 (r : ℝ)) ∧ Tendsto b atTop (𝓝 (r : ℝ)) := by
  have hq n : poissonLowerTail r (a n) ≤ poissonLowerTail r r :=
    (poissonLowerTail_strictMonoOn hr (ha n).1.le r.coe_nonneg (ha n).2).le
  have hwlim : Tendsto (fun n => b n-a n) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => by linarith [(ha n).2, hb n])
      (fun n => show b n-a n ≤ 2*lam n*poissonLowerTail r r from by
        rw [hw n]; exact mul_le_mul_of_nonneg_left (hq n) (by have := hlam n; positivity))
    simpa using (hlim.const_mul 2).mul_const (poissonLowerTail r r)
  constructor
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun n => norm_nonneg _)
      (fun n => show ‖a n-(r : ℝ)‖ ≤ b n-a n from by
        rw [Real.norm_eq_abs, abs_of_neg (sub_neg.mpr (ha n).2)]
        linarith [hb n]) hwlim
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun n => norm_nonneg _)
      (fun n => show ‖b n-(r : ℝ)‖ ≤ b n-a n from by
        rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr (hb n))]
        linarith [(ha n).2]) hwlim

/-- In the sampling regime the upper threshold diverges: a bounded upper
threshold would retain positive tail mass and force its width to diverge. -/
theorem poissonMean_upperThreshold_tendsto_atTop {r : ℝ≥0} (hr : 0 < r)
    (lam a b : ℕ → ℝ) (hlam : ∀ n, 0 < lam n) (ha : ∀ n, 0 < a n)
    (hbal : ∀ n, poissonLowerTail r (a n) = poissonUpperTail r (b n))
    (hw : ∀ n, b n-a n = 2*lam n*poissonLowerTail r (a n))
    (hlim : Tendsto lam atTop atTop) : Tendsto b atTop atTop := by
  apply tendsto_atTop.mpr
  intro B
  have hU := poissonUpperTail_pos hr B
  filter_upwards [hlim.eventually (eventually_gt_atTop (B/(2*poissonUpperTail r B)))] with n hn
  by_contra h
  have hb : b n < B := lt_of_not_ge h
  have htail := (poissonUpperTail_strictAnti hr).antitone hb.le
  have hlarge : B < 2*lam n*poissonUpperTail r B := by
    have hh := (div_lt_iff₀ (by positivity : 0 < 2*poissonUpperTail r B)).mp hn
    nlinarith
  have hwidth := hw n
  rw [hbal n] at hwidth
  have hm := mul_le_mul_of_nonneg_left htail (by have := hlam n; positivity : 0 ≤ 2*lam n)
  linarith [ha n]

/-- The balanced lower threshold tends to zero when the upper one diverges. -/
theorem poissonMean_lowerThreshold_tendsto_zero {r : ℝ≥0} (hr : 0 < r)
    (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 ≤ b n)
    (hbal : ∀ n, poissonLowerTail r (a n) = poissonUpperTail r (b n))
    (hlim : Tendsto b atTop atTop) : Tendsto a atTop (𝓝 0) := by
  have htail := radialExcess_tendsto_zero (poisson_integrable_id r) b hb hlim
  change Tendsto (fun n => poissonUpperTail r (b n)) atTop (𝓝 0) at htail
  apply tendsto_order.mpr
  constructor
  · intro l hl
    exact Eventually.of_forall fun n => hl.trans (ha n)
  · intro u hu
    have hL : 0 < poissonLowerTail r u := by
      have hh := poissonLowerTail_strictMonoOn hr (by simp : (0 : ℝ) ∈ Set.Ici 0) hu.le hu
      rwa [poissonLowerTail_zero] at hh
    filter_upwards [htail.eventually (gt_mem_nhds hL)] with n hn
    by_contra h
    have hm := (poissonLowerTail_strictMonoOn hr).monotoneOn hu.le (ha n).le (le_of_not_gt h)
    rw [hbal n] at hm
    exact (not_lt_of_ge hm) hn

/-- The actual root-defined sampling-normalized constant tends to ν. -/
theorem poissonMean_lambdaConstant_tendsto_sampling {r : ℝ≥0} (hr : 0 < r)
    (lam a b : ℕ → ℝ) (hlam : ∀ n, 0 < lam n)
    (ha : ∀ n, 0 < a n ∧ a n < (r : ℝ)) (hb : ∀ n, (r : ℝ) < b n)
    (hbal : ∀ n, poissonLowerTail r (a n) = poissonUpperTail r (b n))
    (hw : ∀ n, b n-a n = 2*lam n*poissonLowerTail r (a n))
    (hlim : Tendsto lam atTop atTop) :
    Tendsto (fun n => (r : ℝ)/poissonClippedIncrement r (a n) (b n)) atTop (𝓝 (r : ℝ)) := by
  have hbtop := poissonMean_upperThreshold_tendsto_atTop hr lam a b hlam (fun n => (ha n).1) hbal hw hlim
  have hazero := poissonMean_lowerThreshold_tendsto_zero hr a b (fun n => (ha n).1)
    (fun n => r.coe_nonneg.trans (hb n).le) hbal hbtop
  have hD := poissonClippedCount_increment_tendsto_one hr a b (fun n => (ha n).1.le)
    (fun n => ((ha n).2.trans (hb n)).le) hazero hbtop
  have hh := (tendsto_const_nhds (x := (r : ℝ))).div hD (by norm_num : (1 : ℝ) ≠ 0)
  rw [div_one] at hh
  convert! hh using 1

/-- In the privacy regime D/(b−a) tends to the central Poisson mass,
including integer means and arbitrary tie behavior at the mean. -/
theorem poissonMean_increment_div_width_tendsto {r : ℝ≥0} (hr : 0 < r)
    (lam a b : ℕ → ℝ) (hlam : ∀ n, 0 < lam n)
    (ha : ∀ n, 0 < a n ∧ a n < (r : ℝ)) (hb : ∀ n, (r : ℝ) < b n)
    (hw : ∀ n, b n-a n = 2*lam n*poissonLowerTail r (a n))
    (hlim : Tendsto lam atTop (𝓝 0)) :
    Tendsto (fun n => poissonClippedIncrement r (a n) (b n)/(b n-a n)) atTop
      (𝓝 ((poissonMeasure r).real {⌊(r : ℝ)⌋₊})) := by
  obtain ⟨hat,hbt⟩ := poissonMean_thresholds_tendsto_private hr lam a b hlam ha hb hw hlim
  have hab n : a n < b n := (ha n).2.trans (hb n)
  have hp := poissonClippedCount_scorePairing_tendsto_mass hr a b hab hat hbt
  apply hp.congr
  intro n
  exact poissonClippedStatistic_covariance hr (hab n)

/-- The actual root-defined privacy-normalized constant λν/D tends to the
exact endpoint, rather than merely agreeing with an independently defined value. -/
theorem poissonMean_lambdaConstant_tendsto_private {r : ℝ≥0} (hr : 0 < r)
    (lam a b : ℕ → ℝ) (hlam : ∀ n, 0 < lam n)
    (ha : ∀ n, 0 < a n ∧ a n < (r : ℝ)) (hb : ∀ n, (r : ℝ) < b n)
    (hbal : ∀ n, poissonLowerTail r (a n) = poissonUpperTail r (b n))
    (hw : ∀ n, b n-a n = 2*lam n*poissonLowerTail r (a n))
    (hlim : Tendsto lam atTop (𝓝 0)) :
    Tendsto (fun n => lam n*((r : ℝ)/poissonClippedIncrement r (a n) (b n))) atTop
      (𝓝 (1/(2*((poissonMeasure r).real {⌊(r : ℝ)⌋₊})^2))) := by
  obtain ⟨hat,_⟩ := poissonMean_thresholds_tendsto_private hr lam a b hlam ha hb hw hlim
  have hq := (continuous_poissonLowerTail r).tendsto (r : ℝ) |>.comp hat
  rw [poissonLowerTail_mean] at hq
  have hD := poissonMean_increment_div_width_tendsto hr lam a b hlam ha hb hw hlim
  have hp : 0 < (poissonMeasure r).real {⌊(r : ℝ)⌋₊} := poissonMeasure_real_singleton_pos _ hr
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hh := (tendsto_const_nhds (x := (r : ℝ))).div ((hq.const_mul 2).mul hD)
    (by positivity : 2*((r : ℝ)*(poissonMeasure r).real {⌊(r : ℝ)⌋₊})*
      (poissonMeasure r).real {⌊(r : ℝ)⌋₊} ≠ 0)
  have hc : (r : ℝ)/(2*((r : ℝ)*(poissonMeasure r).real {⌊(r : ℝ)⌋₊})*
      (poissonMeasure r).real {⌊(r : ℝ)⌋₊}) = 1/(2*((poissonMeasure r).real {⌊(r : ℝ)⌋₊})^2) := by
    field_simp
  rw [hc] at hh
  apply hh.congr
  intro n
  have hqn : 0 < poissonLowerTail r (a n) := by
    rw [hbal n]
    exact poissonUpperTail_pos hr _
  have hn := hlam n
  have hdn := poissonClippedIncrement_pos hr ((ha n).2.trans (hb n)) hqn rfl (hbal n).symm
  simp only [Function.comp_apply, Pi.div_apply]
  rw [hw n]
  field_simp

/-- The privacy-regime width asymptotic retains its exact central mass. -/
theorem poissonMean_width_div_lambda_tendsto {r : ℝ≥0} (hr : 0 < r)
    (lam a b : ℕ → ℝ) (hlam : ∀ n, 0 < lam n)
    (ha : ∀ n, 0 < a n ∧ a n < (r : ℝ)) (hb : ∀ n, (r : ℝ) < b n)
    (hw : ∀ n, b n-a n = 2*lam n*poissonLowerTail r (a n))
    (hlim : Tendsto lam atTop (𝓝 0)) :
    Tendsto (fun n => (b n-a n)/lam n) atTop
      (𝓝 (2*((r : ℝ)*(poissonMeasure r).real {⌊(r : ℝ)⌋₊}))) := by
  obtain ⟨hat,_⟩ := poissonMean_thresholds_tendsto_private hr lam a b hlam ha hb hw hlim
  have hq := (continuous_poissonLowerTail r).tendsto (r : ℝ) |>.comp hat
  rw [poissonLowerTail_mean] at hq
  apply (hq.const_mul 2).congr
  intro n
  simp only [Function.comp_apply]
  rw [hw n]
  have hn := hlam n
  field_simp

/-- Continuous privacy extension of the actual unified Poisson constant. -/
theorem poissonMean_unifiedConstant_tendsto_private {r : ℝ≥0} (hr : 0 < r)
    (lam a b : ℕ → ℝ) (hlam : ∀ n, 0 < lam n)
    (ha : ∀ n, 0 < a n ∧ a n < (r : ℝ)) (hb : ∀ n, (r : ℝ) < b n)
    (hbal : ∀ n, poissonLowerTail r (a n) = poissonUpperTail r (b n))
    (hw : ∀ n, b n-a n = 2*lam n*poissonLowerTail r (a n))
    (hlim : Tendsto lam atTop (𝓝 0)) :
    let hbeta (n : ℕ) : lam n/(1+lam n) ∈ Set.Icc (0 : ℝ) 1 := by
      have hn := hlam n
      exact ⟨(div_pos hn (by positivity)).le, (div_le_one (by positivity)).mpr (by linarith)⟩
    Tendsto (fun n => unifiedEfficiencyConstant (poissonMeanScore r)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) (hbeta n)) atTop
      (𝓝 (ENNReal.ofReal (1/(2*((poissonMeasure r).real {⌊(r : ℝ)⌋₊})^2)))) := by
  dsimp only
  have ht := poissonMean_lambdaConstant_tendsto_private hr lam a b hlam ha hb hbal hw hlim
  have hd : Tendsto (fun n => 1+lam n) atTop (𝓝 (1 : ℝ)) := by
    simpa using tendsto_const_nhds.add hlim
  have hf : Tendsto (fun n => (lam n/(1+lam n))*(r : ℝ)/poissonClippedIncrement r (a n) (b n))
      atTop (𝓝 (1/(2*((poissonMeasure r).real {⌊(r : ℝ)⌋₊})^2))) := by
    have hh := ht.div hd (by norm_num : (1 : ℝ) ≠ 0)
    rw [div_one] at hh
    apply hh.congr
    intro n
    simp only [Pi.div_apply]
    ring
  apply (ENNReal.continuous_ofReal.tendsto _ |>.comp hf).congr
  intro n
  have hq : 0 < poissonLowerTail r (a n) := by rw [hbal n]; exact poissonUpperTail_pos hr _
  exact (poissonMean_unifiedConstant hr ((ha n).2.trans (hb n)) hq (hlam n)
    rfl (hbal n).symm (hw n)).symm

/-- Continuous sampling extension of the same actual unified constant. -/
theorem poissonMean_unifiedConstant_tendsto_sampling {r : ℝ≥0} (hr : 0 < r)
    (lam a b : ℕ → ℝ) (hlam : ∀ n, 0 < lam n)
    (ha : ∀ n, 0 < a n ∧ a n < (r : ℝ)) (hb : ∀ n, (r : ℝ) < b n)
    (hbal : ∀ n, poissonLowerTail r (a n) = poissonUpperTail r (b n))
    (hw : ∀ n, b n-a n = 2*lam n*poissonLowerTail r (a n))
    (hlim : Tendsto lam atTop atTop) :
    let hbeta (n : ℕ) : lam n/(1+lam n) ∈ Set.Icc (0 : ℝ) 1 := by
      have hn := hlam n
      exact ⟨(div_pos hn (by positivity)).le, (div_le_one (by positivity)).mpr (by linarith)⟩
    Tendsto (fun n => unifiedEfficiencyConstant (poissonMeanScore r)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) (hbeta n)) atTop (𝓝 (ENNReal.ofReal (r : ℝ))) := by
  dsimp only
  have ht := poissonMean_lambdaConstant_tendsto_sampling hr lam a b hlam ha hb hbal hw hlim
  have hshare : Tendsto (fun n => lam n/(1+lam n)) atTop (𝓝 (1 : ℝ)) := by
    have hi := tendsto_inv_atTop_zero.comp (tendsto_const_nhds.add_atTop hlim :
      Tendsto (fun n => 1+lam n) atTop atTop)
    have hh : Tendsto (fun n => 1-(1+lam n)⁻¹) atTop (𝓝 (1 : ℝ)) := by
      simpa using tendsto_const_nhds.sub hi
    apply hh.congr
    intro n
    have hn := hlam n
    field_simp
    ring
  have hf : Tendsto (fun n => (lam n/(1+lam n))*(r : ℝ)/poissonClippedIncrement r (a n) (b n))
      atTop (𝓝 (r : ℝ)) := by
    have hh := hshare.mul ht
    rw [one_mul] at hh
    apply hh.congr
    intro n
    ring
  apply (ENNReal.continuous_ofReal.tendsto _ |>.comp hf).congr
  intro n
  have hq : 0 < poissonLowerTail r (a n) := by rw [hbal n]; exact poissonUpperTail_pos hr _
  exact (poissonMean_unifiedConstant hr ((ha n).2.trans (hb n)) hq (hlam n)
    rfl (hbal n).symm (hw n)).symm

/-- Transport the variational constant from the DQM package to the actual-law score. -/
theorem poissonMeanDQM_unifiedConstant (θ : poissonMeanDomain)
    (W : Matrix (Fin 1) (Fin 1) ℝ) {β : ℝ} (hβ : β ∈ Set.Icc 0 1) :
    unifiedEfficiencyConstant (poissonMeanDQM.score θ) W hβ =
      unifiedEfficiencyConstant (poissonMeanScore (Real.toNNReal (θ.val 0))) W hβ := by
  have htransport {μ ν : Measure ℕ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      (s : Score μ 1) (t : Score ν 1) (hμ : μ = ν) (hf : s.toFun = t.toFun) :
      unifiedEfficiencyConstant s W hβ = unifiedEfficiencyConstant t W hβ := by
    subst ν
    have he : s = t := by
      cases s
      cases t
      cases hf
      rfl
    rw [he]
  exact htransport _ _ (poissonMeanDQM_law θ) (poissonMeanDQM_score θ)

/-- Exact local minimax risk for the actual Poisson family at every privacy share.
The law is extended by the zero-mean Poisson law outside the positive domain;
the original shrinking windows lie inside that domain eventually. -/
theorem poissonMean_local_minimax_tendsto (θ₀ : poissonMeanDomain)
    (W : E 1 →L[ℝ] E 1) (hW : PositiveSemidefinite W)
    (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hR : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (hbudget : Tendsto (fun n : ℕ => (n : ℝ)^2*ρ n) atTop atTop)
    (hradius : Tendsto (fun n : ℕ => (R n : ℝ)*
      Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n))) atTop (𝓝 0))
    {β : ℝ} (hβ : β ∈ Set.Icc 0 1)
    (hshare : Tendsto (fun n : ℕ => (n : ℝ)*ρ n/(1+(n : ℝ)*ρ n)) atTop (𝓝 β)) :
    Tendsto (fun n : ℕ => ENNReal.ofReal
      ((commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n))⁻¹)*
      privateMinimaxRisk (fun θ : E 1 => poissonMeasure (Real.toNNReal (θ 0))) id n (ρ n) W
        {θ | ∃ u : E 1, ‖u‖ ≤ (R n : ℝ) ∧ θ = θ₀.val+
          Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n)) • u}) atTop
      (𝓝 (unifiedEfficiencyConstant (poissonMeanScore (Real.toNNReal (θ₀.val 0)))
        (operatorMatrix 1 W) hβ)) := by
  have hh := poissonMeanDQM.unifiedLocal_minimax_tendsto θ₀
    poissonMeanDQM_densityL1_contDiffOn W hW (poissonMeanDQM_fisher_posDef θ₀)
    R ρ hρ hR hbudget hradius hβ hshare
  rw [poissonMeanDQM_unifiedConstant] at hh
  have hlaw (θ : E 1) : Measure.count.withDensity
      (fun n => (poissonMeanDQM.density θ n : ℝ≥0∞)) =
        poissonMeasure (Real.toNNReal (θ 0)) := poissonMeanNNRealDensity_law _
  simpa only [hlaw] using hh

/-- Every admissible original affine window eventually has strictly positive means. -/
theorem poissonMean_windows_eventually_positive (θ₀ : poissonMeanDomain)
    (R : ℕ → ℝ≥0) (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (hR : Tendsto (fun n => (R n : ℝ)*a n) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, {θ | ∃ u : E 1, ‖u‖ ≤ (R n : ℝ) ∧ θ = θ₀.val+a n • u} ⊆
      poissonMeanDomain := by
  filter_upwards [affineParameterWindows_eventually_subset poissonMeanDomain_isOpen θ₀.val θ₀.property
    (fun n => (R n : ℝ)) a ha hR] with n hn
  rintro θ ⟨u, hu, rfl⟩
  exact hn u hu

/-- Absolute compact minimax efficiency for the actual positive-mean Poisson family.
The limit is the supremum of the parameter-dependent efficiency constants. -/
theorem poissonMean_compact_minimax_tendsto
    {K : Set (E 1)} (hK : IsCompact K) (hne : K.Nonempty)
    (hKU : K ⊆ poissonMeanDomain) (hregular : K = closure (interior K))
    {W : Matrix (Fin 1) (Fin 1) ℝ} (hW : W.PosSemidef) (hW0 : W ≠ 0)
    {β : ℝ} (hβ : β ∈ Set.Icc 0 1)
    (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hb : Tendsto (fun n : ℕ => (n : ℝ)^2*ρ n) atTop atTop)
    (hshare : Tendsto (fun n : ℕ => (n : ℝ)*ρ n/(1+(n : ℝ)*ρ n)) atTop (𝓝 β)) :
    Tendsto (fun n : ℕ => ENNReal.ofReal
      ((commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n))⁻¹)*
      privateMinimaxRisk (fun θ : E 1 => poissonMeasure (Real.toNNReal (θ 0))) id n (ρ n)
        ((operatorMatrix 1).symm W) K) atTop
      (𝓝 (⨆ θ : K, unifiedEfficiencyConstant
        (poissonMeanScore (Real.toNNReal (θ.val 0))) W hβ)) := by
  have hh := poissonMeanDQM.compactMinimax_tendsto poissonMeanDQM_densityL1_contDiffOn
    hK hne hKU hregular hW hW0 hβ (fun θ _ => poissonMeanDQM_fisher_posDef θ)
    (poissonMeanDQM_injOn.mono hKU) poissonMeanDQM_fisher_continuous.continuousOn ρ hρ hb hshare
  have heq : (⨆ θ : {θ : poissonMeanDomain | θ.val ∈ K},
      unifiedEfficiencyConstant (poissonMeanDQM.score θ.val) W hβ) =
      ⨆ θ : K, unifiedEfficiencyConstant (poissonMeanScore (Real.toNNReal (θ.val 0))) W hβ := by
    apply le_antisymm
    · apply iSup_le
      intro θ
      rw [poissonMeanDQM_unifiedConstant]
      exact le_iSup_of_le (⟨θ.val.val, θ.property⟩ : K) le_rfl
    · apply iSup_le
      intro θ
      apply le_iSup_of_le (⟨⟨θ.val, hKU θ.property⟩, θ.property⟩ :
        {θ : poissonMeanDomain | θ.val ∈ K})
      rw [poissonMeanDQM_unifiedConstant]
  rw [heq] at hh
  have hlaw (θ : E 1) : Measure.count.withDensity
      (fun n => (poissonMeanDQM.density θ n : ℝ≥0∞)) =
      poissonMeasure (Real.toNNReal (θ 0)) := poissonMeanNNRealDensity_law _
  simpa only [hlaw] using hh

/-- Relative compact minimax efficiency is one, with the true parameter-dependent
normalization and all Poisson regularity assumptions discharged. -/
theorem poissonMean_compact_relative_tendsto
    {K : Set (E 1)} (hK : IsCompact K) (hne : K.Nonempty)
    (hKU : K ⊆ poissonMeanDomain) (hregular : K = closure (interior K))
    {W : Matrix (Fin 1) (Fin 1) ℝ} (hW : W.PosSemidef) (hW0 : W ≠ 0)
    {β : ℝ} (hβ : β ∈ Set.Icc 0 1)
    (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hb : Tendsto (fun n : ℕ => (n : ℝ)^2*ρ n) atTop atTop)
    (hshare : Tendsto (fun n : ℕ => (n : ℝ)*ρ n/(1+(n : ℝ)*ρ n)) atTop (𝓝 β)) :
    Tendsto (fun n => poissonMeanDQM.compactRelativeMinimaxRisk K W hβ ρ n)
      atTop (𝓝 1) :=
  poissonMeanDQM.compactRelativeMinimax_tendsto poissonMeanDQM_densityL1_contDiffOn
    hK hne hKU hregular hW hW0 hβ (fun θ _ => poissonMeanDQM_fisher_posDef θ)
    (poissonMeanDQM_injOn.mono hKU) poissonMeanDQM_fisher_continuous.continuousOn ρ hρ hb hshare

/-- The same clipped count in the canonical mean coordinate for actual releases. -/
def poissonClippedMeanStatistic (a b : ℝ) (hab : a < b) : UnitDiameterStatistic ℕ (E 1) where
  toFun n := (poissonClippedStatistic a b hab).toFun n • EuclideanSpace.basisFun (Fin 1) ℝ 0
  measurable_toFun := (poissonClippedStatistic a b hab).measurable_toFun.smul measurable_const
  diameter_le := by
    intro n m
    rw [← sub_smul, norm_smul]
    simpa using (poissonClippedStatistic a b hab).diameter_le n m

theorem poissonClippedMeanStatistic_scoreMatrix {r : ℝ≥0} (hr : 0 < r)
    {a b : ℝ} (hab : a < b) :
    statisticScoreMatrix (poissonMeanScore r) (poissonClippedMeanStatistic a b hab) =
      (poissonClippedIncrement r a b/(b-a)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  subst i j
  rw [statisticScoreMatrix_apply]
  simp only [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right,
    conj_trivial, one_mul, poissonMeanScore_apply, poissonClippedMeanStatistic,
    PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ite_true, mul_one,
    Matrix.smul_apply, Matrix.one_apply_eq]
  exact poissonClippedStatistic_covariance hr hab

theorem poissonClippedMeanStatistic_covariance (r : ℝ≥0) {a b : ℝ} (hab : a < b) :
    statisticCovarianceMatrix (poissonClippedMeanStatistic a b hab) (poissonMeasure r) =
      (variance (poissonClippedCount a b) (poissonMeasure r)/(b-a)^2) •
        (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  subst i j
  rw [statisticCovarianceMatrix_apply]
  have he : centeredStatistic (poissonClippedMeanStatistic a b hab) (poissonMeasure r) =
      fun n => ((poissonClippedStatistic a b hab).toFun n-
        ∫ k, (poissonClippedStatistic a b hab).toFun k ∂poissonMeasure r) •
          EuclideanSpace.basisFun (Fin 1) ℝ 0 := by
    funext n
    simp only [centeredStatistic, poissonClippedMeanStatistic, integral_smul_const, sub_smul]
  rw [he]
  simp only [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
  simp only [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right,
    PiLp.single_apply, ite_true, conj_trivial, mul_one,
    Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
  simp_rw [← pow_two]
  rw [← variance_eq_integral (poissonClippedStatistic a b hab).measurable_toFun.aemeasurable]
  change variance (fun n => poissonClippedCount a b n/(b-a)) (poissonMeasure r) = _
  simp only [div_eq_mul_inv, variance_mul_const, inv_pow]

/-- The actual inverse-covariance trace, with both sampling and privacy contributions. -/
theorem poissonClippedMeanStatistic_inverseRisk {r : ℝ≥0} (hr : 0 < r)
    {a b : ℝ} (hab : a < b) (hD : poissonClippedIncrement r a b ≠ 0) (β : ℝ) :
    Matrix.trace ((statisticScoreMatrix (poissonMeanScore r) (poissonClippedMeanStatistic a b hab))⁻¹ *
      mixedCovariance (statisticCovarianceMatrix (poissonClippedMeanStatistic a b hab) (poissonMeasure r)) β *
      ((statisticScoreMatrix (poissonMeanScore r) (poissonClippedMeanStatistic a b hab))⁻¹).conjTranspose) =
        (β*variance (poissonClippedCount a b) (poissonMeasure r)+(1-β)*(b-a)^2/2)/
          (poissonClippedIncrement r a b)^2 := by
  rw [poissonClippedMeanStatistic_scoreMatrix hr hab, poissonClippedMeanStatistic_covariance r hab]
  simp [Matrix.inv_subsingleton, Matrix.trace, Matrix.mul_apply, mixedCovariance]
  have hw : b-a ≠ 0 := sub_ne_zero.mpr hab.ne'
  field_simp

theorem poissonClippedMeanStatistic_det_ne_zero {r : ℝ≥0} (hr : 0 < r)
    {a b : ℝ} (hab : a < b) (hD : poissonClippedIncrement r a b ≠ 0) :
    (statisticScoreMatrix (poissonMeanScore r) (poissonClippedMeanStatistic a b hab)).det ≠ 0 := by
  rw [poissonClippedMeanStatistic_scoreMatrix hr hab]
  simpa using div_ne_zero hD (sub_ne_zero.mpr hab.ne')

/-- The prescribed expanding family has the actual inverse-risk limit ν at the sampling endpoint. -/
theorem poissonClippedMeanStatistic_samplingRisk_tendsto {r : ℝ≥0} (hr : 0 < r)
    (a b : ℕ → ℝ) (ha0 : ∀ n, 0 ≤ a n) (hab : ∀ n, a n < b n)
    (hD : ∀ n, poissonClippedIncrement r (a n) (b n) ≠ 0)
    (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop atTop) :
    Tendsto (fun n => Matrix.trace
      ((statisticScoreMatrix (poissonMeanScore r) (poissonClippedMeanStatistic (a n) (b n) (hab n)))⁻¹ *
        mixedCovariance (statisticCovarianceMatrix (poissonClippedMeanStatistic (a n) (b n) (hab n))
          (poissonMeasure r)) 1 *
        ((statisticScoreMatrix (poissonMeanScore r) (poissonClippedMeanStatistic (a n) (b n) (hab n)))⁻¹).conjTranspose))
      atTop (𝓝 (r : ℝ)) := by
  have hv := poissonClippedCount_variance_tendsto r a b ha0 (fun n => (hab n).le) ha hb
  have hd := poissonClippedCount_increment_tendsto_one hr a b ha0 (fun n => (hab n).le) ha hb
  simp_rw [poissonClippedMeanStatistic_inverseRisk hr (hab _) (hD _) 1]
  simp only [one_mul, sub_self, zero_mul, zero_div, add_zero]
  have hh := hv.div (hd.pow 2) (by norm_num : (1 : ℝ)^2 ≠ 0)
  simp only [one_pow, div_one] at hh
  convert! hh using 1

theorem poissonMeanDQM_scoreMatrix (θ : poissonMeanDomain) (Φ : UnitDiameterStatistic ℕ (E 1)) :
    statisticScoreMatrix (poissonMeanDQM.score θ) Φ =
      statisticScoreMatrix (poissonMeanScore (Real.toNNReal (θ.val 0))) Φ := by
  ext i j
  simp_rw [statisticScoreMatrix_apply, poissonMeanDQM_score]
  rw [poissonMeanDQM_law]

theorem poissonMeanDQM_covariance (θ : poissonMeanDomain) (Φ : UnitDiameterStatistic ℕ (E 1)) :
    statisticCovarianceMatrix Φ (Measure.count.withDensity
      (fun n => (poissonMeanDQM.density θ.val n : ℝ≥0∞))) =
    statisticCovarianceMatrix Φ (poissonMeasure (Real.toNNReal (θ.val 0))) := by
  have htransport {μ ν : Measure ℕ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      (he : μ = ν) : statisticCovarianceMatrix Φ μ = statisticCovarianceMatrix Φ ν := by
    subst ν
    rfl
  exact htransport (poissonMeanDQM_law θ)

theorem poissonClippedMeanStatistic_DQM_samplingRisk_tendsto (θ : poissonMeanDomain)
    (a b : ℕ → ℝ) (ha0 : ∀ n, 0 ≤ a n) (hab : ∀ n, a n < b n)
    (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop atTop) :
    Tendsto (fun k => Matrix.trace
      ((statisticScoreMatrix (poissonMeanDQM.score θ) (poissonClippedMeanStatistic (a k) (b k) (hab k)))⁻¹ *
        mixedCovariance (statisticCovarianceMatrix (poissonClippedMeanStatistic (a k) (b k) (hab k))
          (Measure.count.withDensity (fun n => (poissonMeanDQM.density θ.val n : ℝ≥0∞)))) 1 *
        ((statisticScoreMatrix (poissonMeanDQM.score θ) (poissonClippedMeanStatistic (a k) (b k) (hab k)))⁻¹).conjTranspose))
      atTop (𝓝 (θ.val 0)) := by
  have hr : 0 < Real.toNNReal (θ.val 0) := Real.toNNReal_pos.mpr θ.property
  have hd k : poissonClippedIncrement (Real.toNNReal (θ.val 0)) (a k) (b k) ≠ 0 :=
    (poissonClippedCount_increment_pos hr (ha0 k) (hab k)).ne'
  have hh := poissonClippedMeanStatistic_samplingRisk_tendsto hr a b ha0 hab hd ha hb
  rw [Real.coe_toNNReal _ θ.property.le] at hh
  simp only [poissonMeanDQM_scoreMatrix, poissonMeanDQM_covariance]
  convert! hh using 1

/-- Any prescribed expanding count-clipping family admits a slow index schedule
whose actual Gaussian releases and local mean inverses attain the sampling benchmark. -/
theorem poissonMean_exists_clipped_sampling_risk (θ₀ : poissonMeanDomain)
    (a b : ℕ → ℝ) (ha0 : ∀ k, 0 ≤ a k) (hab : ∀ k, a k < b k)
    (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop atTop)
    (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hbudget : Tendsto (fun n : ℕ => (n : ℝ)^2*ρ n) atTop atTop)
    (hradius : Tendsto (fun n : ℕ => (R n : ℝ)*
      Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n))) atTop (𝓝 0))
    (hshare : Tendsto (fun n : ℕ => (n : ℝ)*ρ n/(1+(n : ℝ)*ρ n)) atTop (𝓝 1)) :
    let Φ := fun k => poissonClippedMeanStatistic (a k) (b k) (hab k)
    ∃ (j : ℕ → ℕ) (F : ℕ → E 1 → E 1) (hm : ∀ k, Measurable (F k)),
      Tendsto j atTop atTop ∧
      Tendsto (fun n => a (j n)) atTop (𝓝 0) ∧
      Tendsto (fun n => b (j n)) atTop atTop ∧
      (∀ k, poissonMeanDQM.IsStatisticMeanInverse θ₀ (Φ k) (F k)) ∧
      (∀ n, IsZCDP ((gaussianEmpiricalMean (Φ (j n)) n (ρ n)).postprocess
        (F (j n)) (hm (j n))) (ρ n)) ∧
      (∀ n (θ : poissonMeanDomain), quadraticRisk
        ((gaussianEmpiricalMean (Φ (j n)) n (ρ n)).postprocess (F (j n)) (hm (j n)))
        (iidLaw (poissonMeasure (Real.toNNReal (θ.val 0))) n)
        (ContinuousLinearMap.id ℝ (E 1)) θ.val ≠ ⊤) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ u : E 1, ‖u‖ ≤ (R n : ℝ) →
        let θ := θ₀.val+Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n)) • u
        |(quadraticRisk ((gaussianEmpiricalMean (Φ (j n)) n (ρ n)).postprocess
          (F (j n)) (hm (j n))) (iidLaw (poissonMeasure (Real.toNNReal (θ 0))) n)
          (ContinuousLinearMap.id ℝ (E 1)) θ).toReal /
          commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n)-θ₀.val 0| < ε := by
  let Φ := fun k => poissonClippedMeanStatistic (a k) (b k) (hab k)
  let r := Real.toNNReal (θ₀.val 0)
  have hr : 0 < r := Real.toNNReal_pos.mpr θ₀.property
  have hD k : poissonClippedIncrement r (a k) (b k) ≠ 0 :=
    (poissonClippedCount_increment_pos hr (ha0 k) (hab k)).ne'
  have hdet k : (statisticScoreMatrix (poissonMeanDQM.score θ₀) (Φ k)).det ≠ 0 := by
    rw [poissonMeanDQM_scoreMatrix]
    exact poissonClippedMeanStatistic_det_ne_zero hr (hab k) (hD k)
  have hid : operatorMatrix 1 (ContinuousLinearMap.id ℝ (E 1)) =
      (1 : Matrix (Fin 1) (Fin 1) ℝ) := LinearMap.toMatrix_id _
  have hW : PositiveSemidefinite (ContinuousLinearMap.id ℝ (E 1)) := by
    apply (operatorMatrix_posSemidef_iff _).mp
    rw [hid]
    exact Matrix.PosSemidef.one
  have hlaw (θ : E 1) : Measure.count.withDensity
      (fun n => (poissonMeanDQM.density θ n : ℝ≥0∞)) =
      poissonMeasure (Real.toNNReal (θ 0)) := poissonMeanNNRealDensity_law _
  have hC := poissonClippedMeanStatistic_DQM_samplingRisk_tendsto θ₀ a b ha0 hab ha hb
  have hC' : Tendsto (fun k => Matrix.trace (operatorMatrix 1 (ContinuousLinearMap.id ℝ (E 1)) *
      ((statisticScoreMatrix (poissonMeanDQM.score θ₀) (Φ k))⁻¹ *
        mixedCovariance (statisticCovarianceMatrix (Φ k)
          (Measure.count.withDensity (fun n => (poissonMeanDQM.density θ₀.val n : ℝ≥0∞)))) 1 *
        ((statisticScoreMatrix (poissonMeanDQM.score θ₀) (Φ k))⁻¹).conjTranspose)))
      atTop (𝓝 (θ₀.val 0)) := by
    simpa only [hid, Matrix.one_mul] using hC
  let scale := fun n : ℕ => Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n))
  let A := fun n => {θ : poissonMeanDomain | ∃ u : E 1, ‖u‖ ≤ (R n : ℝ) ∧ θ.val = θ₀.val+scale n • u}
  have he (n : ℕ) : ((n : ℝ)*Real.sqrt (ρ n))^2 = (n : ℝ)^2*ρ n := by
    rw [mul_pow, Real.sq_sqrt (hρ n).le]
  have hs := commonVarianceScale_tendsto_zero_of_budget ρ (fun n => (hρ n).le) hbudget
  have hA := affineParameterWindows_shrink θ₀ (fun n => (R n : ℝ)) scale
    (fun n => Real.sqrt_nonneg _) hradius
  obtain ⟨j, F, hm, hj, hInv, hp, hf, hRisk⟩ :=
    poissonMeanDQM.exists_prescribedStatistic_diagonal_uniformRisk poissonMeanDQM_densityL1_contDiffOn
      θ₀ Φ hdet (ContinuousLinearMap.id ℝ (E 1)) hW 1 (θ₀.val 0) hC' A ρ hA
      (Eventually.of_forall hρ) (by simpa only [he] using hs)
      (by simpa only [he, samplingShare_budget_eq _ (hρ _).le] using hshare)
  refine ⟨j, F, hm, hj, ha.comp hj, hb.comp hj, hInv, fun n => hp n (hρ n), ?_, ?_⟩
  · intro n θ
    simpa only [hlaw] using hf n θ
  · intro ε hε
    filter_upwards [hRisk ε hε, poissonMean_windows_eventually_positive θ₀ R scale
      (fun n => Real.sqrt_nonneg _) hradius] with n hn hpos
    intro u hu
    have hθ := hpos ⟨u, hu, rfl⟩
    have hh := hn ⟨θ₀.val+scale n • u, hθ⟩ ⟨u, hu, rfl⟩
    simpa only [hlaw, he] using hh

end FormalDP
