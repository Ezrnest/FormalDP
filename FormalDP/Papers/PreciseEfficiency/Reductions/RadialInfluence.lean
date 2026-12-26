import FormalDP.Papers.PreciseEfficiency.Reductions.FixedStatistic
import FormalDP.Probability.RadialClipping
/-!
# Radial influence normalization

The positive-dimensional spherical reduction sharpens the radial shape using
its true essential amplitude, then normalizes to a bounded scalar competitor.
The reverse construction recovers the full scalar variational identity
`eq:trans-radial-quotient`, including both privacy-share endpoints.
-/

open MeasureTheory Filter
open scoped RealInnerProductSpace
noncomputable section
namespace FormalDP.EllipsoidInfluence
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {p : ℕ}
    {s : Score μ p}
/-- Patch null radii and tighten the scalar shape to the true essential amplitude.
The same feasible pair improves all privacy-share objectives. -/
theorem exists_tightRadial (e : EllipsoidInfluence s) (hs : s.IsSpherical) (hp : 0 < p) :
    ∃ T : X → E p, Measurable T ∧ s.toFun =ᵐ[μ] T ∧
      ∃ h : ℝ → ℝ, StronglyMeasurable h ∧ h 0 = 0 ∧
        ∃ M : ℝ, 0 < M ∧ M = radialEssentialBound (μ.map (fun x => ‖T x‖)) h ∧
          (∀ r, |h r| ≤ M) ∧ (∫ x, ‖T x‖ * h ‖T x‖ ∂μ) = (p : ℝ) ∧
          ∃ e' : EllipsoidInfluence s,
            e'.toFun = (fun x => h ‖T x‖ • (‖T x‖⁻¹ • T x)) ∧
            e'.shape = (4*M^2) • (1 : Matrix (Fin p) (Fin p) ℝ) ∧
            ∀ β ∈ Set.Icc (0 : ℝ) 1, e'.objective β ≤ e.objective β := by
  obtain ⟨T, hT, ht, h, hh, h0, hb, hc, e₁, he₁, hQ₁, hobj⟩ := e.exists_radial hs
  let R : X → ℝ := fun x => ‖T x‖
  have hR : Measurable R := hT.norm
  let ν := μ.map R
  haveI : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).mpr inferInstance
  let q := Matrix.trace e.shape / p
  have hq : 0 < q := by
    have hi := (orthogonalMatrixAverage_posDef e.posDef).diag_pos (i := (⟨0, hp⟩ : Fin p))
    rw [orthogonalMatrixAverage_eq_scalar] at hi
    simpa [q] using hi
  have hbν : ∀ᵐ r ∂ν, 4 * |h r|^2 ≤ q := by
    apply (ae_map_iff hR.aemeasurable (measurableSet_le (by fun_prop) measurable_const)).mpr
    exact Eventually.of_forall fun x => hb (T x)
  have hCν : ∀ᵐ r ∂ν, |h r| ≤ Real.sqrt q / 2 := hbν.mono fun r hr => by
    nlinarith [Real.sq_sqrt hq.le, Real.sqrt_nonneg q, abs_nonneg (h r)]
  have hcν : (∫ r, r * h r ∂ν) = (p : ℝ) := by
    rw [show (∫ r, r * h r ∂ν) = ∫ x, R x * h (R x) ∂μ from
      integral_map hR.aemeasurable (stronglyMeasurable_id.mul hh).aestronglyMeasurable]
    exact hc
  let M := radialEssentialBound ν h
  have hM : 0 < M := radialEssentialBound_pos hCν (Nat.cast_pos.mpr hp) hcν
  have hMq : 4*M^2 ≤ q := radialEssentialBound_sq_le hq.le hbν
  let g := boundedRadialVersion ν h
  obtain ⟨hg, hgb, hga, hgz⟩ := boundedRadialVersion_spec hh hCν
  have hg0 : g 0 = 0 := hgz 0 h0
  have hae : (fun x => g (R x)) =ᵐ[μ] fun x => h (R x) := ae_of_ae_map hR.aemeasurable hga
  have hnew : (fun x => g (R x) • (‖T x‖⁻¹ • T x)) =ᵐ[μ] e₁.toFun := by
    filter_upwards [hae] with x hx
    simp only [he₁]
    rw [hx]
  have hl : MemLp (fun x => g (R x) • (‖T x‖⁻¹ • T x)) 2 μ :=
    (memLp_congr_ae hnew).mpr e₁.memLp
  have hmean : (∫ x, g (R x) • (‖T x‖⁻¹ • T x) ∂μ) = 0 := (integral_congr_ae hnew).trans e₁.centered
  have hcal : scoreOperator s (fun x => g (R x) • (‖T x‖⁻¹ • T x)) hl = ContinuousLinearMap.id ℝ (E p) := by
    rw [← e₁.calibrated]
    ext1 v
    apply integral_congr_ae
    exact hnew.mono fun x hx => congrArg (fun w => ⟪s.toFun x, v⟫ • w) hx
  have hd : ∀ v w : E p, ⟪g ‖v‖ • (‖v‖⁻¹ • v) - g ‖w‖ • (‖w‖⁻¹ • w),
      (operatorMatrix p).symm ((4*M^2) • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹
        (g ‖v‖ • (‖v‖⁻¹ • v) - g ‖w‖ • (‖w‖⁻¹ • w))⟫ ≤ 1 := by
    apply (odd_scalar_ellipsoid_iff (f := fun v => g ‖v‖ • (‖v‖⁻¹ • v))
      (fun v => by simp) (by positivity : 0 < 4*M^2)).mpr
    intro v
    rw [radial_amplitude_norm hg0]
    have hh := hgb ‖v‖
    nlinarith [abs_nonneg (g ‖v‖)]
  let e' : EllipsoidInfluence s := {
    toFun := fun x => g (R x) • (‖T x‖⁻¹ • T x)
    measurable_toFun := (hg.measurable.comp hR).smul (hR.inv.smul hT)
    shape := (4*M^2) • 1
    posDef := Matrix.PosDef.one.smul (by positivity)
    diameter_le := fun x y => hd (T x) (T y)
    memLp := hl
    centered := hmean
    calibrated := hcal }
  refine ⟨T, hT, ht, g, hg, hg0, M, hM, ?_, hgb, ?_, e', rfl, rfl, ?_⟩
  · exact (essSup_congr_ae (hga.mono fun r hr => congrArg abs hr)).symm
  · exact (integral_congr_ae (hae.mono fun x hx => congrArg (fun v => R x * v) hx)).trans hc
  · intro β hβ
    apply le_trans ?_ (hobj β hβ)
    have he : (∫ x, ‖e'.toFun x‖^2 ∂μ) = ∫ x, ‖e₁.toFun x‖^2 ∂μ :=
      integral_congr_ae (hnew.mono fun x hx => congrArg (fun v => ‖v‖^2) hx)
    have htrace : Matrix.trace e'.shape ≤ Matrix.trace e₁.shape := by
      change Matrix.trace ((4*M^2) • (1 : Matrix (Fin p) (Fin p) ℝ)) ≤ _
      rw [hQ₁]
      simp only [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
      exact mul_le_mul_of_nonneg_right hMq (Nat.cast_nonneg p)
    exact add_le_add (by rw [he]) (mul_le_mul_of_nonneg_left htrace (by linarith [hβ.2]))
/-- Normalize a tightened radial influence to a unit-bounded scalar competitor.
The actual feasible objective equals the manuscript radial quotient for every beta. -/
theorem exists_normalizedRadial (e : EllipsoidInfluence s) (hs : s.IsSpherical) (hp : 0 < p) :
    ∃ T : X → E p, Measurable T ∧ s.toFun =ᵐ[μ] T ∧
      ∃ f : ℝ → ℝ, StronglyMeasurable f ∧ f 0 = 0 ∧ (∀ r, |f r| ≤ 1) ∧
        0 < (∫ x, ‖T x‖ * f ‖T x‖ ∂μ) ∧
        ∃ e' : EllipsoidInfluence s,
          ∀ β ∈ Set.Icc (0 : ℝ) 1,
            e'.objective β = (p : ℝ)^2 *
              (β * (∫ x, (f ‖T x‖)^2 ∂μ) + 2*p*(1-β)) /
                (∫ x, ‖T x‖ * f ‖T x‖ ∂μ)^2 ∧
            e'.objective β ≤ e.objective β := by
  obtain ⟨T, hT, ht, h, hh, h0, M, hM, _, hb, hc, e', he', hQ', hobj⟩ :=
    e.exists_tightRadial hs hp
  let f : ℝ → ℝ := fun r => h r / M
  have hf : StronglyMeasurable f :=
    (show Continuous (fun a : ℝ => a / M) from continuous_id.div_const M).comp_stronglyMeasurable hh
  have hf0 : f 0 = 0 := by simp [f, h0]
  have hfb (r : ℝ) : |f r| ≤ 1 := by
    rw [show |f r| = |h r| / M by simp [f, abs_div, abs_of_pos hM]]
    exact (div_le_one hM).mpr (hb r)
  have hc' : (∫ x, ‖T x‖ * f ‖T x‖ ∂μ) = (p : ℝ) / M := by
    simp only [f, ← mul_div_assoc]
    rw [integral_div, hc]
  have hpos : 0 < (∫ x, ‖T x‖ * f ‖T x‖ ∂μ) := by rw [hc']; positivity
  have hf2 : (∫ x, (f ‖T x‖)^2 ∂μ) = (∫ x, (h ‖T x‖)^2 ∂μ) / M^2 := by
    simp only [f, div_pow]
    exact integral_div _ _
  have he : (∫ x, ‖e'.toFun x‖^2 ∂μ) = ∫ x, (h ‖T x‖)^2 ∂μ := by
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    simp [he', radial_amplitude_norm h0]
  refine ⟨T, hT, ht, f, hf, hf0, hfb, hpos, e', ?_⟩
  intro β hβ
  refine ⟨?_, hobj β hβ⟩
  change β * (∫ x, ‖e'.toFun x‖^2 ∂μ) + (1-β)/2 * Matrix.trace e'.shape = _
  rw [he, hQ', hf2, hc']
  simp only [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  have hp' : (p : ℝ) ≠ 0 := (Nat.cast_pos.mpr hp).ne'
  field_simp
  ring
end FormalDP.EllipsoidInfluence

namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {p : ℕ}
/-- Realize any bounded measurable radial amplitude with positive calibration.
At radius zero the vector vanishes even when `f 0 ≠ 0`, so the objective
is bounded above by the scalar quotient without restricting competitors. -/
theorem exists_ellipsoid_of_radial (s : Score μ p) (hs : s.IsSpherical) (hp : 0 < p)
    (f : ℝ → ℝ) (hf : StronglyMeasurable f) (hb : ∀ r, |f r| ≤ 1)
    (ha : 0 < ∫ x, ‖s.toFun x‖ * f ‖s.toFun x‖ ∂μ) :
    ∃ e : EllipsoidInfluence s, ∀ β ∈ Set.Icc (0 : ℝ) 1,
      e.objective β ≤ (p : ℝ)^2 *
        (β * (∫ x, (f ‖s.toFun x‖)^2 ∂μ) + 2*p*(1-β)) /
          (∫ x, ‖s.toFun x‖ * f ‖s.toFun x‖ ∂μ)^2 := by
  let a := ∫ x, ‖s.toFun x‖ * f ‖s.toFun x‖ ∂μ
  let k : ℝ := p / a
  have ha' : 0 < a := ha
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hk : 0 < k := div_pos (Nat.cast_pos.mpr hp) ha
  let T := s.memLp.aestronglyMeasurable.mk s.toFun
  have hT : Measurable T := s.memLp.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have ht : s.toFun =ᵐ[μ] T := s.memLp.aestronglyMeasurable.ae_eq_mk
  let v : E p → E p := fun z => f ‖z‖ • unitDirection z
  have hv : Measurable v := (hf.measurable.comp measurable_norm).smul unitDirection_measurable
  have hvnorm (z : E p) : ‖v z‖ ≤ |f ‖z‖| := by
    simp only [v, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (unitDirection_norm_le z) (abs_nonneg _)).trans_eq (mul_one _)
  have hvb (z : E p) : ‖v z‖ ≤ 1 := (hvnorm z).trans (hb _)
  have heq (G : E p ≃ₗᵢ[ℝ] E p) (z : E p) : v (G z) = G (v z) := by
    simp [v, unitDirection_isometry]
  let Φ : UnitDiameterStatistic X (E p) := {
    toFun := fun x => (1/2 : ℝ) • v (T x)
    measurable_toFun := (hv.comp hT).const_smul (1/2 : ℝ)
    diameter_le := by
      intro x y
      have hx : ‖(1/2 : ℝ) • v (T x)‖ ≤ 1/2 := by simpa [norm_smul] using mul_le_mul_of_nonneg_left (hvb (T x)) (by norm_num : (0 : ℝ) ≤ 1/2)
      have hy : ‖(1/2 : ℝ) • v (T y)‖ ≤ 1/2 := by simpa [norm_smul] using mul_le_mul_of_nonneg_left (hvb (T y)) (by norm_num : (0 : ℝ) ≤ 1/2)
      exact (norm_sub_le _ _).trans (by linarith) }
  have hΦ : Φ.toFun =ᵐ[μ] fun x => (1/2 : ℝ) • v (s.toFun x) := by
    filter_upwards [ht] with x hx
    simp [Φ, hx]
  have hop : scoreOperator s Φ.toFun (Φ.memLp μ 2) = (a/(2*p)) • ContinuousLinearMap.id ℝ (E p) := by
    rw [sphericalScore_equivariant_scoreOperator s hs hp Φ (fun z => (1/2 : ℝ) • v z)
      (hv.const_smul (1/2 : ℝ)) (fun G z => by simp [heq]) hΦ]
    have hi (z : E p) : ⟪z, (1/2 : ℝ) • v z⟫ = (1/2 : ℝ) * (‖z‖ * f ‖z‖) := by
      simp [v, inner_smul_right, unitDirection_inner, mul_comm]
    simp_rw [hi]
    rw [integral_const_mul]
    congr 1
    dsimp [a]
    ring
  let ψ : X → E p := fun x => k • v (T x)
  have hψ : Measurable ψ := (hv.comp hT).const_smul k
  have hl : MemLp ψ 2 μ := MemLp.of_bound hψ.aestronglyMeasurable k (Eventually.of_forall fun x => by
    simpa [ψ, norm_smul, abs_of_pos hk] using mul_le_mul_of_nonneg_left (hvb (T x)) hk.le)
  have hmean : (∫ x, ψ x ∂μ) = 0 := by
    have hn (z : E p) : v (-z) = -v z := heq (LinearIsometryEquiv.neg ℝ) z
    have hh := (hs.centralSymmetry.comp hv).integral_eq
    simp only [Function.comp_apply, hn, integral_neg] at hh
    have hz : (∫ x, v (s.toFun x) ∂μ) = 0 := by
      have hz2 : (2 : ℝ) • (∫ x, v (s.toFun x) ∂μ) = 0 := by
        rw [two_smul]
        exact eq_neg_iff_add_eq_zero.mp hh
      exact (smul_eq_zero.mp hz2).resolve_left (by norm_num)
    have ht' : (∫ x, v (T x) ∂μ) = ∫ x, v (s.toFun x) ∂μ :=
      integral_congr_ae (ht.mono fun x hx => congrArg v hx.symm)
    simp only [ψ]
    rw [integral_smul, ht', hz, smul_zero]
  have hc : scoreOperator s ψ hl = ContinuousLinearMap.id ℝ (E p) := by
    ext1 h
    have hh := congrArg (fun A : E p →L[ℝ] E p => A h) hop
    change (∫ x, ⟪s.toFun x, h⟫ • ((1/2 : ℝ) • v (T x)) ∂μ) = (a/(2*p)) • h at hh
    simp_rw [smul_comm _ (1/2 : ℝ), integral_smul] at hh
    rw [scoreOperator_apply]
    change (∫ x, ⟪s.toFun x, h⟫ • (k • v (T x)) ∂μ) = h
    simp_rw [smul_comm _ k, integral_smul]
    have hk' : k = (2*k)*(1/2) := by ring
    rw [hk', mul_smul, hh, ← mul_smul]
    have he : (2*k)*(a/(2*p)) = 1 := by dsimp [k]; field_simp [ha'.ne', hp'.ne']
    rw [he, one_smul]
  have hd : ∀ x y, ⟪ψ x - ψ y,
      (operatorMatrix p).symm ((4*k^2) • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹ (ψ x - ψ y)⟫ ≤ 1 := by
    have hball : ∀ z : E p, 4 * ‖k • v z‖^2 ≤ 4*k^2 := by
      intro z
      have hh := hvb z
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hk]
      have hn : k * ‖v z‖ ≤ k := (mul_le_mul_of_nonneg_left hh hk.le).trans_eq (mul_one _)
      exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ (by positivity) hk.le).mpr hn) (by norm_num)
    have hall := (odd_scalar_ellipsoid_iff (f := fun z => k • v z)
      (fun z => by simp [v, unitDirection]) (by positivity : 0 < 4*k^2)).mpr hball
    exact fun x y => hall (T x) (T y)
  let e : EllipsoidInfluence s := {
    toFun := ψ
    measurable_toFun := hψ
    shape := (4*k^2) • 1
    posDef := Matrix.PosDef.one.smul (by positivity)
    diameter_le := hd
    memLp := hl
    centered := hmean
    calibrated := hc }
  have he : (∫ x, ‖ψ x‖^2 ∂μ) ≤ k^2 * (∫ x, (f ‖s.toFun x‖)^2 ∂μ) := by
    have hfL : MemLp (fun x => f ‖s.toFun x‖) 2 μ := MemLp.of_bound
      (hf.measurable.comp_aemeasurable s.memLp.aemeasurable.norm).aestronglyMeasurable 1
      (Eventually.of_forall fun x => by simpa using hb ‖s.toFun x‖)
    rw [← integral_const_mul]
    apply integral_mono_ae hl.norm.integrable_sq (hfL.integrable_sq.const_mul _)
    filter_upwards [ht] with x hx
    have hv' := hvnorm (T x)
    simp only [ψ, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hx]
    exact mul_le_mul_of_nonneg_left (by simpa only [sq_abs] using (sq_le_sq₀ (norm_nonneg _) (abs_nonneg _)).mpr hv') (sq_nonneg k)
  refine ⟨e, fun β hβ => ?_⟩
  change β*(∫ x, ‖ψ x‖^2 ∂μ)+(1-β)/2*Matrix.trace ((4*k^2) • (1 : Matrix (Fin p) (Fin p) ℝ)) ≤ _
  calc
    _ ≤ β*(k^2*(∫ x, (f ‖s.toFun x‖)^2 ∂μ)) + (1-β)/2*Matrix.trace ((4*k^2) • (1 : Matrix (Fin p) (Fin p) ℝ)) :=
      add_le_add (mul_le_mul_of_nonneg_left he hβ.1) le_rfl
    _ = _ := by
      simp only [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
      dsimp [k, a]
      ring
/-- The full scalar competitor class in `eq:trans-radial-quotient`.
Signed amplitudes and arbitrary values at zero are permitted. -/
structure RadialCompetitor (s : Score μ p) where
  toFun : ℝ → ℝ
  stronglyMeasurable : StronglyMeasurable toFun
  bound : ∀ r, |toFun r| ≤ 1
  pairing_pos : 0 < ∫ x, ‖s.toFun x‖ * toFun ‖s.toFun x‖ ∂μ

namespace RadialCompetitor
variable {s : Score μ p}
/-- The dimension-scaled radial quotient in `eq:trans-radial-quotient`. -/
def objective (f : RadialCompetitor s) (β : ℝ) : ℝ :=
  (p : ℝ)^2 * (β*(∫ x, (f.toFun ‖s.toFun x‖)^2 ∂μ)+2*p*(1-β)) /
    (∫ x, ‖s.toFun x‖ * f.toFun ‖s.toFun x‖ ∂μ)^2

omit [IsProbabilityMeasure μ] in
theorem objective_nonneg (f : RadialCompetitor s) {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ f.objective β := by
  have hi : 0 ≤ ∫ x, (f.toFun ‖s.toFun x‖)^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hb : 0 ≤ 1-β := sub_nonneg.mpr hβ.2
  have hb0 : 0 ≤ β := hβ.1
  unfold objective
  positivity

/-- One feasible influence improves the scalar objective for every share. -/
theorem exists_ellipsoid (f : RadialCompetitor s) (hs : s.IsSpherical) (hp : 0 < p) :
    ∃ e : EllipsoidInfluence s, ∀ β ∈ Set.Icc (0 : ℝ) 1, e.objective β ≤ f.objective β :=
  exists_ellipsoid_of_radial s hs hp f.toFun f.stronglyMeasurable f.bound f.pairing_pos
end RadialCompetitor

namespace EllipsoidInfluence
variable {s : Score μ p}
/-- Normalize any feasible influence into the full radial competitor class. -/
theorem exists_radialCompetitor (e : EllipsoidInfluence s) (hs : s.IsSpherical) (hp : 0 < p) :
    ∃ f : RadialCompetitor s, ∀ β ∈ Set.Icc (0 : ℝ) 1, f.objective β ≤ e.objective β := by
  obtain ⟨T, _, ht, f, hf, _, hb, ha, e', he⟩ := e.exists_normalizedRadial hs hp
  have hc : (∫ x, ‖s.toFun x‖ * f ‖s.toFun x‖ ∂μ) = ∫ x, ‖T x‖ * f ‖T x‖ ∂μ :=
    integral_congr_ae (ht.mono fun x hx => congrArg (fun v : E p => ‖v‖ * f ‖v‖) hx)
  have h2 : (∫ x, (f ‖s.toFun x‖)^2 ∂μ) = ∫ x, (f ‖T x‖)^2 ∂μ :=
    integral_congr_ae (ht.mono fun x hx => congrArg (fun v : E p => (f ‖v‖)^2) hx)
  let F : RadialCompetitor s := ⟨f, hf, hb, hc.symm ▸ ha⟩
  refine ⟨F, fun β hβ => ?_⟩
  obtain ⟨heq, hle⟩ := he β hβ
  apply le_trans (le_of_eq ?_) hle
  change (p : ℝ)^2 * (β*(∫ x, (f ‖s.toFun x‖)^2 ∂μ)+2*p*(1-β)) /
    (∫ x, ‖s.toFun x‖ * f ‖s.toFun x‖ ∂μ)^2 = _
  rw [hc, h2, ← heq]
end EllipsoidInfluence

/-- Full radial variational identity (`eq:trans-radial-quotient`),
with the constant factor `p²` inside the infimum. No minimizer is assumed. -/
theorem unifiedEfficiencyConstant_eq_iInf_radial (s : Score μ p) (hs : s.IsSpherical) (hp : 0 < p)
    (hI : (operatorMatrix p (fisherInformation s)).PosDef)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    (unifiedEfficiencyConstant s 1 hβ).toReal = ⨅ f : RadialCompetitor s, f.objective β := by
  obtain ⟨Φ, _⟩ := exists_nearOptimal_invertibleScoreStatistic s Matrix.PosSemidef.one hI hβ
    (by norm_num : (0 : ℝ) < 1)
  letI : Nonempty (EllipsoidInfluence s) := ⟨Φ.ellipsoid⟩
  obtain ⟨f₀, _⟩ := Φ.ellipsoid.exists_radialCompetitor hs hp
  letI : Nonempty (RadialCompetitor s) := ⟨f₀⟩
  have hbe : BddBelow (Set.range (fun e : EllipsoidInfluence s => e.objective β)) :=
    ⟨0, by rintro _ ⟨e, rfl⟩; exact e.objective_nonneg hβ⟩
  have hbf : BddBelow (Set.range (fun f : RadialCompetitor s => f.objective β)) :=
    ⟨0, by rintro _ ⟨f, rfl⟩; exact f.objective_nonneg hβ⟩
  rw [unifiedEfficiencyConstant_eq_iInf_ellipsoid s hI hβ]
  apply le_antisymm
  · apply le_ciInf
    intro f
    obtain ⟨e, he⟩ := f.exists_ellipsoid hs hp
    exact (ciInf_le hbe e).trans (he β hβ)
  · apply le_ciInf
    intro e
    obtain ⟨f, hf⟩ := e.exists_radialCompetitor hs hp
    exact (ciInf_le hbf f).trans (hf β hβ)
/-- Extended-valued form of the full radial variational identity
(`eq:trans-radial-quotient`). -/
theorem unifiedEfficiencyConstant_eq_iInf_radial_extended (s : Score μ p)
    (hs : s.IsSpherical) (hp : 0 < p)
    (hI : (operatorMatrix p (fisherInformation s)).PosDef)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    unifiedEfficiencyConstant s 1 hβ =
      ⨅ f : RadialCompetitor s, ENNReal.ofReal (f.objective β) := by
  obtain ⟨Φ, _⟩ := exists_nearOptimal_invertibleScoreStatistic s Matrix.PosSemidef.one hI hβ
    (by norm_num : (0 : ℝ) < 1)
  obtain ⟨f₀, _⟩ := Φ.ellipsoid.exists_radialCompetitor hs hp
  letI : Nonempty (RadialCompetitor s) := ⟨f₀⟩
  rw [← ENNReal.ofReal_iInf, ← unifiedEfficiencyConstant_eq_iInf_radial s hs hp hI hβ,
    ENNReal.ofReal_toReal (unifiedEfficiencyConstant_ne_top s Matrix.PosSemidef.one hβ hI)]
end FormalDP
