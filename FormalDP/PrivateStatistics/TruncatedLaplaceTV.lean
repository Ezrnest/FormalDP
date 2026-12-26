import FormalDP.Privacy.ApproximateDPTruncatedLaplace
import FormalDP.Probability.TotalVariation

/-!
# PrivateStatistics / TruncatedLaplaceTV

The truncated-Laplace location law has an event-wise affine shift bound with
an exposed-boundary defect.  This file converts that bound to the actual
event-defined probability TV modulus.  The argument is measure-level and does
not use a common-density or absolute-continuity assumption on the two laws.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace FormalDP

/-- The capped TV modulus supplied by the truncated-Laplace shift estimate. -/
def truncatedLaplaceTVModulus (κ L h : ℝ) : ℝ≥0∞ :=
  min 1 (ENNReal.ofReal
    (Real.exp (κ * h) - 1 + truncatedLaplaceBoundaryMass κ L h))

theorem truncatedLaplaceBoundaryMass_tendsto_zero
    (κ L : ℝ) (hκ : 0 < κ) (hL : 0 < L) :
    Tendsto (fun h : ℝ => truncatedLaplaceBoundaryMass κ L h)
      (𝓝 0) (𝓝 0) := by
  have hc : Continuous (fun h : ℝ =>
      truncatedLaplaceNormalizer κ L * (1 - Real.exp (-κ * h)) *
        Real.exp (-κ * (L - h)) / κ) := by
    fun_prop
  have hc0 : ContinuousAt (fun h : ℝ =>
      truncatedLaplaceNormalizer κ L * (1 - Real.exp (-κ * h)) *
        Real.exp (-κ * (L - h)) / κ) 0 := hc.continuousAt
  simpa [truncatedLaplaceBoundaryMass] using hc0.tendsto

theorem truncatedLaplaceBoundaryMass_le_linear
    (κ L h : ℝ) (hκ : 0 < κ) (hL : 0 < L)
    (hh : 0 ≤ h) (hhL : h ≤ L) :
    truncatedLaplaceBoundaryMass κ L h ≤
      truncatedLaplaceNormalizer κ L * h := by
  have hstrip : 1 - Real.exp (-κ * h) ≤ κ * h := by
    have haux := Real.add_one_le_exp (-κ * h)
    linarith
  have hexp : Real.exp (-κ * (L - h)) ≤ 1 := by
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg hκ.le (sub_nonneg.mpr hhL)]
  have hn : 0 ≤ truncatedLaplaceNormalizer κ L := by
    unfold truncatedLaplaceNormalizer
    have hden : 0 < 2 * (1 - Real.exp (-κ * L)) := by
      have hκL : 0 < κ * L := mul_pos hκ hL
      have he : Real.exp (-κ * L) < 1 :=
        Real.exp_lt_one_iff.mpr (by linarith)
      positivity
    positivity
  have hcoef :
      0 ≤ truncatedLaplaceNormalizer κ L * Real.exp (-κ * (L - h)) / κ := by
    positivity
  have hstep := mul_le_mul_of_nonneg_left hstrip hcoef
  have hstep' :
      truncatedLaplaceNormalizer κ L * (1 - Real.exp (-κ * h)) *
          Real.exp (-κ * (L - h)) / κ ≤
        truncatedLaplaceNormalizer κ L * (κ * h) *
          Real.exp (-κ * (L - h)) / κ := by
    simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hstep
  have hcoef' : 0 ≤ truncatedLaplaceNormalizer κ L * (κ * h) / κ := by
    positivity
  have hstep'' :
      truncatedLaplaceNormalizer κ L * (κ * h) *
          Real.exp (-κ * (L - h)) / κ ≤
        truncatedLaplaceNormalizer κ L * (κ * h) * 1 / κ := by
    simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using
      (mul_le_mul_of_nonneg_left hexp hcoef')
  rw [truncatedLaplaceBoundaryMass]
  calc
    truncatedLaplaceNormalizer κ L * (1 - Real.exp (-κ * h)) *
        Real.exp (-κ * (L - h)) / κ ≤
        truncatedLaplaceNormalizer κ L * (κ * h) *
          Real.exp (-κ * (L - h)) / κ := hstep'
    _ ≤ truncatedLaplaceNormalizer κ L * (κ * h) * 1 / κ := hstep''
    _ = truncatedLaplaceNormalizer κ L * h := by
      field_simp [ne_of_gt hκ]

/- The exponential part of the shift estimate is also locally linear.  The
   upper radius bound is kept explicit: it is what turns the local slope
   `κ exp (κ h)` into the uniform slope `κ exp (κ L)`. -/
theorem truncatedLaplaceTVModulus_le_linear
    (κ L h : ℝ) (hκ : 0 < κ) (hL : 0 < L)
    (hh : 0 ≤ h) (hhL : h ≤ L) :
    truncatedLaplaceTVModulus κ L h ≤
      ENNReal.ofReal
        (h * (κ * Real.exp (κ * L) + truncatedLaplaceNormalizer κ L)) := by
  have hstrip : 1 - Real.exp (-κ * h) ≤ κ * h := by
    have haux := Real.add_one_le_exp (-κ * h)
    linarith
  have hcoef : 0 ≤ κ * h := mul_nonneg hκ.le hh
  have hexp : Real.exp (κ * h) ≤ Real.exp (κ * L) := by
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hhL hκ.le)
  have hscaled : Real.exp (κ * h) * (1 - Real.exp (-κ * h)) ≤
      Real.exp (κ * h) * (κ * h) :=
    mul_le_mul_of_nonneg_left hstrip (Real.exp_pos _).le
  have hexp_sub : Real.exp (κ * h) - 1 ≤
      κ * h * Real.exp (κ * L) := by
    have hleft : Real.exp (κ * h) * (1 - Real.exp (-κ * h)) =
        Real.exp (κ * h) - 1 := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      ring_nf
      simp
      ring
    have hright : Real.exp (κ * h) * (κ * h) ≤
        Real.exp (κ * L) * (κ * h) :=
      mul_le_mul_of_nonneg_right hexp hcoef
    calc
      Real.exp (κ * h) - 1 =
          Real.exp (κ * h) * (1 - Real.exp (-κ * h)) := hleft.symm
      _ ≤ Real.exp (κ * h) * (κ * h) := hscaled
      _ ≤ Real.exp (κ * L) * (κ * h) := hright
      _ = κ * h * Real.exp (κ * L) := by ring
  have hmass := truncatedLaplaceBoundaryMass_le_linear κ L h hκ hL hh hhL
  have hsum : Real.exp (κ * h) - 1 +
      truncatedLaplaceBoundaryMass κ L h ≤
      h * (κ * Real.exp (κ * L) + truncatedLaplaceNormalizer κ L) := by
    calc
      Real.exp (κ * h) - 1 +
          truncatedLaplaceBoundaryMass κ L h ≤
          κ * h * Real.exp (κ * L) +
            truncatedLaplaceNormalizer κ L * h :=
        add_le_add hexp_sub hmass
      _ = h * (κ * Real.exp (κ * L) + truncatedLaplaceNormalizer κ L) := by
        ring
  unfold truncatedLaplaceTVModulus
  exact (min_le_right _ _).trans (ENNReal.ofReal_le_ofReal hsum)

theorem truncatedLaplaceTVModulus_tendsto_zero
    (κ L : ℝ) (hκ : 0 < κ) (hL : 0 < L) :
    Tendsto (fun h : ℝ => truncatedLaplaceTVModulus κ L h)
      (𝓝 0) (𝓝 0) := by
  have hmass := truncatedLaplaceBoundaryMass_tendsto_zero κ L hκ hL
  have hexp : Tendsto (fun h : ℝ => Real.exp (κ * h) - 1)
      (𝓝 0) (𝓝 0) := by
    have hce : Continuous (fun h : ℝ => Real.exp (κ * h)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    have hce0 : ContinuousAt (fun h : ℝ => Real.exp (κ * h)) 0 :=
      hce.continuousAt
    simpa using hce0.tendsto.sub_const 1

  have hsum : Tendsto (fun h : ℝ =>
      Real.exp (κ * h) - 1 + truncatedLaplaceBoundaryMass κ L h)
      (𝓝 0) (𝓝 0) := by
    simpa using hexp.add hmass
  have hof : Tendsto (fun h : ℝ => ENNReal.ofReal (
      Real.exp (κ * h) - 1 + truncatedLaplaceBoundaryMass κ L h))
      (𝓝 0) (𝓝 0) :=
    by
      simpa [Function.comp_def] using
        (ENNReal.continuous_ofReal.tendsto 0).comp hsum
  have hone : Tendsto (fun _ : ℝ => (1 : ℝ≥0∞)) (𝓝 0) (𝓝 1) :=
    tendsto_const_nhds
  have hmin : Tendsto (fun h : ℝ => min 1 (ENNReal.ofReal (
      Real.exp (κ * h) - 1 + truncatedLaplaceBoundaryMass κ L h)))
      (𝓝 0) (𝓝 (min 1 (ENNReal.ofReal (0 : ℝ)))) :=
    by simpa using hone.min hof
  simpa [truncatedLaplaceTVModulus] using hmin

theorem truncatedLaplaceLocationDensityLaw_probabilityTV_le
    (κ L θ η : ℝ) (hκ : 0 < κ) (hL : 0 < L)
    (hθL : |θ - η| ≤ L) :
    @probabilityTV ℝ _
      (truncatedLaplaceLocationDensityLaw κ L θ)
      (truncatedLaplaceLocationDensityLaw κ L η)
      (truncatedLaplaceLocationDensityLaw_isProbability κ L θ hκ hL)
      (truncatedLaplaceLocationDensityLaw_isProbability κ L η hκ hL) ≤
      truncatedLaplaceTVModulus κ L |θ - η| := by
  letI : IsProbabilityMeasure (truncatedLaplaceLocationDensityLaw κ L θ) :=
    truncatedLaplaceLocationDensityLaw_isProbability κ L θ hκ hL
  letI : IsProbabilityMeasure (truncatedLaplaceLocationDensityLaw κ L η) :=
    truncatedLaplaceLocationDensityLaw_isProbability κ L η hκ hL
  let h := |θ - η|
  let c : ℝ≥0∞ := ENNReal.ofReal (Real.exp (κ * h))
  let d : ℝ≥0∞ := ENNReal.ofReal (truncatedLaplaceBoundaryMass κ L h)
  have hh : 0 ≤ h := abs_nonneg _
  have hmass : 0 ≤ truncatedLaplaceBoundaryMass κ L h :=
    truncatedLaplaceBoundaryMass_nonneg κ L h hκ hL hh
  have hc : 1 ≤ c := by
    dsimp [c]
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    exact Real.one_le_exp (mul_nonneg hκ.le hh)
  have hc_top : c ≠ ∞ := by
    dsimp [c]
    exact ENNReal.ofReal_ne_top
  have hd_top : d ≠ ∞ := by
    dsimp [d]
    exact ENNReal.ofReal_ne_top
  have hPQ : ∀ A : Set ℝ, MeasurableSet A →
      truncatedLaplaceLocationDensityLaw κ L θ A ≤
        c * truncatedLaplaceLocationDensityLaw κ L η A + d := by
    intro A hA
    have hshift := truncatedLaplaceLocationDensityLaw_event_le
      κ L θ η hκ hL hθL hA
    simpa only [c, d, h] using hshift
  have hQP : ∀ A : Set ℝ, MeasurableSet A →
      truncatedLaplaceLocationDensityLaw κ L η A ≤
        c * truncatedLaplaceLocationDensityLaw κ L θ A + d := by
    intro A hA
    have hshift := truncatedLaplaceLocationDensityLaw_event_le
      κ L η θ hκ hL (by simpa [abs_sub_comm] using hθL) hA
    simpa only [c, d, h, abs_sub_comm] using hshift
  have htv := probabilityTV_le_of_event_affine
    (truncatedLaplaceLocationDensityLaw κ L θ)
    (truncatedLaplaceLocationDensityLaw κ L η) c d hc hc_top hd_top hPQ hQP
  have hraw : probabilityTV (truncatedLaplaceLocationDensityLaw κ L θ)
      (truncatedLaplaceLocationDensityLaw κ L η) ≤
      ENNReal.ofReal (Real.exp (κ * h) - 1 +
        truncatedLaplaceBoundaryMass κ L h) := by
    have hexp : 0 ≤ Real.exp (κ * h) := (Real.exp_pos _).le
    simpa only [c, d, h,
      ENNReal.toReal_ofReal hexp,
      ENNReal.toReal_ofReal hmass] using htv
  unfold truncatedLaplaceTVModulus
  exact le_min (probabilityTV_le_one _ _) hraw

/- The preceding modulus is an actual quantitative TV bound for the
   truncated-Laplace location laws.  This is the form used by dense-input
   and kernel-extension arguments. -/
theorem truncatedLaplaceLocationDensityLaw_probabilityTV_le_linear
    (κ L θ η : ℝ) (hκ : 0 < κ) (hL : 0 < L)
    (hθL : |θ - η| ≤ L) :
    @probabilityTV ℝ _
      (truncatedLaplaceLocationDensityLaw κ L θ)
      (truncatedLaplaceLocationDensityLaw κ L η)
      (truncatedLaplaceLocationDensityLaw_isProbability κ L θ hκ hL)
      (truncatedLaplaceLocationDensityLaw_isProbability κ L η hκ hL) ≤
      ENNReal.ofReal
        (|θ - η| * (κ * Real.exp (κ * L) +
          truncatedLaplaceNormalizer κ L)) := by
  calc
    @probabilityTV ℝ _
        (truncatedLaplaceLocationDensityLaw κ L θ)
        (truncatedLaplaceLocationDensityLaw κ L η)
        (truncatedLaplaceLocationDensityLaw_isProbability κ L θ hκ hL)
        (truncatedLaplaceLocationDensityLaw_isProbability κ L η hκ hL) ≤
        truncatedLaplaceTVModulus κ L |θ - η| :=
      truncatedLaplaceLocationDensityLaw_probabilityTV_le
        κ L θ η hκ hL hθL
    _ ≤ ENNReal.ofReal
        (|θ - η| * (κ * Real.exp (κ * L) +
          truncatedLaplaceNormalizer κ L)) := by
      apply truncatedLaplaceTVModulus_le_linear
        κ L |θ - η| hκ hL (abs_nonneg _) hθL

/-- The actual location laws are continuous in event total variation at a
fixed location.  The proof uses the explicit TV modulus only locally, where
the displacement is eventually within the truncation radius. -/
theorem truncatedLaplaceLocationDensityLaw_probabilityTV_tendsto_zero
    (κ L θ : ℝ) (hκ : 0 < κ) (hL : 0 < L) :
    Tendsto (fun η : ℝ =>
      @probabilityTV ℝ _
        (truncatedLaplaceLocationDensityLaw κ L θ)
        (truncatedLaplaceLocationDensityLaw κ L η)
        (truncatedLaplaceLocationDensityLaw_isProbability κ L θ hκ hL)
        (truncatedLaplaceLocationDensityLaw_isProbability κ L η hκ hL))
      (𝓝 θ) (𝓝 0) := by
  have hsub : Tendsto (fun η : ℝ => θ - η) (𝓝 θ) (𝓝 0) := by
    simpa using
      ((tendsto_const_nhds : Tendsto (fun _ : ℝ => θ) (𝓝 θ) (𝓝 θ)).sub
        tendsto_id)
  have habs : Tendsto (fun η : ℝ => |θ - η|) (𝓝 θ) (𝓝 0) := by
    have h := continuous_abs.continuousAt.tendsto.comp hsub
    convert h using 1
    · funext η
      rfl
    · norm_num
  have hmod : Tendsto (fun η : ℝ =>
      truncatedLaplaceTVModulus κ L |θ - η|) (𝓝 θ) (𝓝 0) := by
    simpa [Function.comp_def] using
      (truncatedLaplaceTVModulus_tendsto_zero κ L hκ hL).comp habs
  have hev : ∀ᶠ η : ℝ in 𝓝 θ, |θ - η| ≤ L := by
    filter_upwards [habs.eventually (eventually_lt_nhds hL)] with η hη
    exact hη.le
  let upper : ℝ → ℝ≥0∞ := fun η =>
    if |θ - η| ≤ L then truncatedLaplaceTVModulus κ L |θ - η| else 1
  have hupper : Tendsto upper (𝓝 θ) (𝓝 0) := by
    apply hmod.congr'
    filter_upwards [hev] with η hη
    simp [upper, hη]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ≥0∞))
      (𝓝 θ) (𝓝 0)) hupper
    (fun η => bot_le) ?_
  intro η
  by_cases hη : |θ - η| ≤ L
  · dsimp [upper]
    rw [ite_eq_left hη]
    exact truncatedLaplaceLocationDensityLaw_probabilityTV_le
      κ L θ η hκ hL hη
  · dsimp [upper]
    rw [ite_eq_right hη]
    letI : IsProbabilityMeasure
        (truncatedLaplaceLocationDensityLaw κ L θ) :=
      truncatedLaplaceLocationDensityLaw_isProbability κ L θ hκ hL
    letI : IsProbabilityMeasure
        (truncatedLaplaceLocationDensityLaw κ L η) :=
      truncatedLaplaceLocationDensityLaw_isProbability κ L η hκ hL
    exact probabilityTV_le_one _ _

end FormalDP
end
