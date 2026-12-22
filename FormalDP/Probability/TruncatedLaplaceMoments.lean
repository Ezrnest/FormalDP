import FormalDP.Probability.TruncatedLaplace
import FormalDP.Probability.Laplace

/-! # Fourth moments of truncated Laplace laws

The truncated law is obtained by conditioning a centered Laplace law on
`[-L,L]`.  Comparing its density with the unconditioned law gives an
exponential-tail fourth-moment estimate that remains useful when the support
radius grows.  The support estimate is also recorded separately for the
finite-radius regime.
-/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology Interval

namespace FormalDP

private lemma truncatedLaplace_den_pos (κ L : ℝ) (hκ : 0 < κ) (hL : 0 < L) :
    0 < 1 - Real.exp (-κ * L) := by
  have hκL : 0 < κ * L := mul_pos hκ hL
  have he : Real.exp (-κ * L) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  linarith

private lemma truncatedLaplace_density_eq_scaled_laplace
    (κ L x : ℝ) (hκ : 0 < κ) (hL : 0 < L)
    (hx : x ∈ Set.Icc (-L) L) :
    truncatedLaplacePDF κ L x =
      (1 / (1 - Real.exp (-κ * L))) * laplaceLocationPDF 0 κ⁻¹ x := by
  rw [truncatedLaplacePDF, Set.indicator_of_mem hx]
  rw [laplaceLocationPDF_eq_exp 0 x (inv_pos.mpr hκ)]
  simp only [sub_zero]
  unfold truncatedLaplaceNormalizer truncatedLaplaceWeight
  have hden : 1 - Real.exp (-κ * L) ≠ 0 :=
    ne_of_gt (truncatedLaplace_den_pos κ L hκ hL)
  field_simp [hden, hκ.ne']

private lemma truncatedLaplace_fourth_density_le
    (κ L x : ℝ) (hκ : 0 < κ) (hL : 0 < L) :
    ENNReal.ofReal (x ^ 4) * ENNReal.ofReal (truncatedLaplacePDF κ L x) ≤
      ENNReal.ofReal (1 / (1 - Real.exp (-κ * L))) *
        (ENNReal.ofReal (x ^ 4) *
          ENNReal.ofReal (laplaceLocationPDF 0 κ⁻¹ x)) := by
  by_cases hx : x ∈ Set.Icc (-L) L
  · have heq := truncatedLaplace_density_eq_scaled_laplace κ L x hκ hL hx
    have hx4 : 0 ≤ x ^ 4 := by positivity
    have hc : 0 ≤ 1 / (1 - Real.exp (-κ * L)) :=
      one_div_nonneg.mpr (le_of_lt (truncatedLaplace_den_pos κ L hκ hL))
    calc
      ENNReal.ofReal (x ^ 4) *
          ENNReal.ofReal (truncatedLaplacePDF κ L x) =
          ENNReal.ofReal (x ^ 4 * truncatedLaplacePDF κ L x) :=
        (ENNReal.ofReal_mul hx4).symm
      _ = ENNReal.ofReal (x ^ 4 *
          (1 / (1 - Real.exp (-κ * L)) *
            laplaceLocationPDF 0 κ⁻¹ x)) := by rw [heq]
      _ = ENNReal.ofReal (1 / (1 - Real.exp (-κ * L))) *
          (ENNReal.ofReal (x ^ 4) *
            ENNReal.ofReal (laplaceLocationPDF 0 κ⁻¹ x)) := by
        rw [ENNReal.ofReal_mul hx4, ENNReal.ofReal_mul hc]
        simp [mul_assoc, mul_comm, mul_left_comm]
    exact le_rfl
  · rw [truncatedLaplacePDF]
    simp [Set.indicator, hx]

/-- The truncated fourth moment is bounded by the fourth moment of the
untruncated Laplace law, with the conditioning factor explicit. -/
theorem truncatedLaplaceLaw_lintegral_fourth_le
    (κ L : ℝ) (hκ : 0 < κ) (hL : 0 < L) :
    (∫⁻ x : ℝ, ENNReal.ofReal (x ^ 4) ∂truncatedLaplaceLaw κ L) ≤
      ENNReal.ofReal (24 / (κ ^ 4 * (1 - Real.exp (-κ * L)))) := by
  have hfd : Measurable (fun x : ℝ =>
      ENNReal.ofReal (truncatedLaplacePDF κ L x)) :=
    (truncatedLaplacePDF_measurable κ L).ennreal_ofReal
  have hfg : Measurable (fun x : ℝ => ENNReal.ofReal (x ^ 4)) := by
    fun_prop
  rw [truncatedLaplaceLaw,
    lintegral_withDensity_eq_lintegral_mul volume hfd hfg]
  refine le_trans (b := ∫⁻ x : ℝ, ENNReal.ofReal (1 - Real.exp (-(κ * L)))⁻¹ *
    (ENNReal.ofReal (x ^ 4) * ENNReal.ofReal (laplaceLocationPDF 0 κ⁻¹ x))) ?_ ?_
  · apply lintegral_mono
    intro x
    simpa [mul_comm] using truncatedLaplace_fourth_density_le κ L x hκ hL
  · have hlapmeas : Measurable (laplaceLocationPDF 0 κ⁻¹) := by
      unfold laplaceLocationPDF standardLaplacePDF
      fun_prop
    have hfdlap : Measurable (fun x : ℝ =>
        ENNReal.ofReal (laplaceLocationPDF 0 κ⁻¹ x)) :=
      hlapmeas.ennreal_ofReal
    have hinner : Measurable (fun x : ℝ =>
        ENNReal.ofReal (x ^ 4) *
          ENNReal.ofReal (laplaceLocationPDF 0 κ⁻¹ x)) := by
      exact hfg.mul hfdlap
    rw [lintegral_const_mul _ hinner]
    have hchange :
        (∫⁻ x : ℝ, ENNReal.ofReal (x ^ 4) *
          ENNReal.ofReal (laplaceLocationPDF 0 κ⁻¹ x) ∂volume) =
          (∫⁻ x : ℝ, ENNReal.ofReal (x ^ 4) ∂laplaceLocationLaw 0 κ⁻¹) := by
      rw [← laplaceLocationPDF_law 0 (inv_pos.mpr hκ)]
      rw [lintegral_withDensity_eq_lintegral_mul volume hfdlap hfg]
      congr 1
      funext x
      simp [mul_comm]
    rw [hchange]
    have hlap := laplaceLocationLaw_lintegral_centered_fourth 0 κ⁻¹
    simp only [sub_zero] at hlap
    rw [hlap]
    have hc : 0 ≤ (1 - Real.exp (-(κ * L)))⁻¹ := by
      apply inv_nonneg.mpr
      simpa [neg_mul] using
        (le_of_lt (truncatedLaplace_den_pos κ L hκ hL))
    rw [← ENNReal.ofReal_mul hc]
    apply ENNReal.ofReal_le_ofReal
    field_simp [ne_of_gt (truncatedLaplace_den_pos κ L hκ hL), hκ.ne']
    exact le_rfl

/-- The finite support gives the complementary bound by `L^4`. -/
theorem truncatedLaplaceLaw_lintegral_fourth_le_of_support
    (κ L : ℝ) (hκ : 0 < κ) (hL : 0 < L) :
    (∫⁻ x : ℝ, ENNReal.ofReal (x ^ 4) ∂truncatedLaplaceLaw κ L) ≤
      ENNReal.ofReal (L ^ 4) := by
  letI := truncatedLaplaceLaw_isProbability κ L hκ hL
  have hae : ∀ᵐ x : ℝ ∂truncatedLaplaceLaw κ L,
      ENNReal.ofReal (x ^ 4) ≤ ENNReal.ofReal (L ^ 4) := by
    filter_upwards [truncatedLaplaceLaw_ae_mem_Icc κ L] with x hx
    apply ENNReal.ofReal_le_ofReal
    have habs : |x| ≤ L := (abs_le).2 hx
    have hp := pow_le_pow_left₀ (abs_nonneg x) habs 4
    calc
      x ^ 4 = |x| ^ 4 := by
        calc
          x ^ 4 = |x ^ 4| := (abs_of_nonneg (by positivity)).symm
          _ = |x| ^ 4 := abs_pow x 4
      _ ≤ L ^ 4 := hp
  calc
    (∫⁻ x : ℝ, ENNReal.ofReal (x ^ 4) ∂truncatedLaplaceLaw κ L) ≤
        ∫⁻ _ : ℝ, ENNReal.ofReal (L ^ 4) ∂truncatedLaplaceLaw κ L :=
      lintegral_mono_ae hae
    _ = ENNReal.ofReal (L ^ 4) := by
      rw [lintegral_const]
      simp

/-- A fourth-moment bound uniform over rates and radii whose rate and
rate-radius product have positive lower bounds. -/
theorem truncatedLaplaceLaw_lintegral_fourth_le_of_rate_scale_lower_bounds
    (κ L a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hκ : a ≤ κ) (hκL : b ≤ κ * L) :
    (∫⁻ x : ℝ, ENNReal.ofReal (x ^ 4) ∂truncatedLaplaceLaw κ L) ≤
      ENNReal.ofReal (24 / (a ^ 4 * (1 - Real.exp (-b)))) := by
  have hκpos : 0 < κ := lt_of_lt_of_le ha hκ
  have hκLpos : 0 < κ * L := lt_of_lt_of_le hb hκL
  have hL : 0 < L := pos_of_mul_pos_right hκLpos (le_of_lt hκpos)
  have hbase := truncatedLaplaceLaw_lintegral_fourth_le κ L hκpos hL
  have hdenκ : 0 < 1 - Real.exp (-κ * L) :=
    truncatedLaplace_den_pos κ L hκpos hL
  have hdena : 0 < 1 - Real.exp (-b) := by
    have he : Real.exp (-b) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hκ4 : a ^ 4 ≤ κ ^ 4 := pow_le_pow_left₀ (le_of_lt ha) hκ 4
  have hexp : Real.exp (-κ * L) ≤ Real.exp (-b) := by
    apply Real.exp_le_exp.mpr
    linarith
  have hden : 1 - Real.exp (-b) ≤ 1 - Real.exp (-κ * L) := by
    linarith
  have hprod : a ^ 4 * (1 - Real.exp (-b)) ≤
      κ ^ 4 * (1 - Real.exp (-κ * L)) := by
    exact mul_le_mul hκ4 hden (le_of_lt hdena) (by positivity)
  have hprodκ : 0 < κ ^ 4 * (1 - Real.exp (-κ * L)) := by
    positivity
  have hproda : 0 < a ^ 4 * (1 - Real.exp (-b)) := by
    positivity
  have hfrac : 24 / (κ ^ 4 * (1 - Real.exp (-κ * L))) ≤
      24 / (a ^ 4 * (1 - Real.exp (-b))) := by
    apply (div_le_div_iff₀ hprodκ hproda).2
    exact mul_le_mul_of_nonneg_left hprod (by norm_num)
  exact hbase.trans (ENNReal.ofReal_le_ofReal hfrac)

/-- The same exponential-tail bound controls the actual scaled noise law. -/
theorem truncatedLaplaceLaw_scaled_lintegral_fourth_le
    (κ L c a b : ℝ) (hκ : 0 < κ) (hL : 0 < L) (hc : 0 < c)
    (ha : 0 < a) (hb : 0 < b) (hrate : a ≤ κ / c) (hprod : b ≤ κ * L) :
    (∫⁻ x : ℝ, ENNReal.ofReal (x ^ 4) ∂
      (truncatedLaplaceLaw κ L).map (fun x => c * x)) ≤
      ENNReal.ofReal (24 / (a ^ 4 * (1 - Real.exp (-b)))) := by
  rw [truncatedLaplaceLaw_map_mul hκ hL hc]
  apply truncatedLaplaceLaw_lintegral_fourth_le_of_rate_scale_lower_bounds
    (κ / c) (c * L) a b ha hb hrate
  have he : κ / c * (c * L) = κ * L := by field_simp
  simpa only [he] using hprod

end FormalDP
