import FormalDP.Papers.PreciseEfficiency.Setup.DPFiniteProfile
import FormalDP.PrivateStatistics.DPProfileLimit

/-!
# Moving-law finite-profile limits

This module specializes the measure-level sequence bridge to the DP scales
used by the paper.  It supplies the numerical factor and defect limits while
leaving the model-specific convergence of the two mixed product output laws
as explicit hypotheses.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace FormalDP

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]

/-! ### Numerical coefficient package -/

/-
The event-level moving-law theorem below needs the finite record factor and
defect as `ℝ≥0∞`-valued sequences.  The underlying finite-profile lemmas are
real-valued, while the record-contraction interface is native `ℝ≥0∞`.
Packaging the two limits here keeps that coercion and the identification with
the limiting profile in one reusable theorem.
-/

/-- The finite DP factor and defect converge jointly to the profile
factor/defect at a positive limiting share.  The exceptional zero-share
indices are allowed before the eventual nonzero condition; no output-law or
weak-convergence assumption is part of this numerical statement. -/
theorem dpFiniteProfile_factor_defect_tendsto_of_positive_share
    {ε δ d : ℕ → ℝ} {κ₀ d₀ : ℝ}
    (hκ₀ : 0 < κ₀)
    (hκ : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ₀))
    (hκne : ∀ᶠ n in atTop, dpKappa (ε n) (δ n) ≠ 0)
    (hd : Tendsto d atTop (𝓝 d₀)) :
    Tendsto
      (fun n =>
        (ENNReal.ofReal (dpFiniteProfileFactor n (ε n) (δ n) (d n)),
          ENNReal.ofReal (dpFiniteProfileDefect n (ε n) (δ n) (d n))))
      atTop (𝓝 (profileFactor κ₀ d₀, profileDefect κ₀ d₀)) := by
  have hfactor_real : Tendsto
      (fun n => dpFiniteProfileFactor n (ε n) (δ n) (d n)) atTop
      (𝓝 (Real.exp (κ₀ * d₀))) := by
    simpa [dpFiniteProfileFactor] using
      (finiteProfileFactor_tendsto hκ hd)
  have hfactor : Tendsto
      (fun n => ENNReal.ofReal
        (dpFiniteProfileFactor n (ε n) (δ n) (d n))) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (κ₀ * d₀)))) := by
    exact (ENNReal.continuous_ofReal.tendsto _).comp hfactor_real
  have hdefect_real : Tendsto
      (fun n => dpFiniteProfileDefect n (ε n) (δ n) (d n)) atTop
      (𝓝 ((1 - κ₀) / κ₀ *
        (Real.exp (κ₀ * d₀) - 1))) := by
    simpa [dpFiniteProfileDefect] using
      (finiteProfileDefect_tendsto_of_eventually_ne_zero
        hκ₀.ne' hκ hd hκne)
  have hdefect : Tendsto
      (fun n => ENNReal.ofReal
        (dpFiniteProfileDefect n (ε n) (δ n) (d n))) atTop
      (𝓝 (ENNReal.ofReal
        ((1 - κ₀) / κ₀ * (Real.exp (κ₀ * d₀) - 1)))) := by
    exact (ENNReal.continuous_ofReal.tendsto _).comp hdefect_real
  have hpair := hfactor.prodMk_nhds hdefect
  have hprofile_defect :
      ENNReal.ofReal ((1 - κ₀) / κ₀ *
        (Real.exp (κ₀ * d₀) - 1)) = profileDefect κ₀ d₀ := by
    rw [profileDefect, dpProfileDelta,
      dpProfilePhi_eq_exp_sub_one_div hκ₀]
    congr 1
    field_simp [hκ₀.ne']
  simpa [profileFactor, hprofile_defect] using hpair

/-- The finite DP factor and defect converge jointly to the zero-share
profile endpoint.  This endpoint uses the totalized finite defect, so it does
not require a quotient by the share; the limiting nonnegative distance is
kept explicit for the identity `profileDefect 0 d₀ = ofReal d₀`. -/
theorem dpFiniteProfile_factor_defect_tendsto_of_zero_share
    {ε δ d : ℕ → ℝ} {d₀ : ℝ}
    (hd₀ : 0 ≤ d₀)
    (hκ : ∀ᶠ n in atTop, dpKappa (ε n) (δ n) = 0)
    (hd : Tendsto d atTop (𝓝 d₀)) :
    Tendsto
      (fun n =>
        (ENNReal.ofReal (dpFiniteProfileFactor n (ε n) (δ n) (d n)),
          ENNReal.ofReal (dpFiniteProfileDefect n (ε n) (δ n) (d n))))
      atTop (𝓝 (profileFactor 0 d₀, profileDefect 0 d₀)) := by
  have hfactor_real : Tendsto
      (fun n => dpFiniteProfileFactor n (ε n) (δ n) (d n)) atTop
      (𝓝 (1 : ℝ)) := by
    apply (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop
      (𝓝 1)).congr'
    filter_upwards [hκ] with n hn
    simp [dpFiniteProfileFactor, finiteProfileFactor, hn]
  have hfactor : Tendsto
      (fun n => ENNReal.ofReal
        (dpFiniteProfileFactor n (ε n) (δ n) (d n))) atTop
      (𝓝 (profileFactor 0 d₀)) := by
    have h := (ENNReal.continuous_ofReal.tendsto (1 : ℝ)).comp hfactor_real
    simpa [Function.comp_def, profileFactor] using h
  have hdefect_real : Tendsto
      (fun n => dpFiniteProfileDefect n (ε n) (δ n) (d n)) atTop
      (𝓝 d₀) := by
    apply hd.congr'
    filter_upwards [hκ] with n hn
    simp [dpFiniteProfileDefect, hn]
  have hdefect : Tendsto
      (fun n => ENNReal.ofReal
        (dpFiniteProfileDefect n (ε n) (δ n) (d n))) atTop
      (𝓝 (profileDefect 0 d₀)) := by
    have h := (ENNReal.continuous_ofReal.tendsto d₀).comp hdefect_real
    simpa [Function.comp_def, profileDefect_zero hd₀] using h
  exact hfactor.prodMk_nhds hdefect

/-! ### Finite local-profile event inequality -/

/-- The finite mixed-product contraction written in the manuscript's local
profile coordinates.  The normalization identity is required only on the
eventual positive-budget tail; finite exceptional indices are irrelevant for
the subsequent limit arguments. -/
theorem mixedIID_record_contraction_finite_profile_event_le
    (P Q : ℕ → Measure X) (M : ∀ n : ℕ, Mechanism X Z n)
    [hPprob : ∀ n, IsProbabilityMeasure (P n)]
    [hQprob : ∀ n, IsProbabilityMeasure (Q n)]
    {ε δ d : ℕ → ℝ}
    (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hd : ∀ n, 0 ≤ d n)
    (hγne : ∀ᶠ n in atTop, dpGamma (ε n) (δ n) ≠ 0)
    (hscale : ∀ᶠ n in atTop,
      (probabilityTV (P n) (Q n)).toReal =
        d n / dpTau n (ε n) (δ n)) :
    ∀ᶠ n in atTop, ∀ A : Set Z, MeasurableSet A →
      ((M n).kernel ∘ₘ mixedIIDLaw (P n) (Q n) n n) A ≤
        ENNReal.ofReal (dpFiniteProfileFactor n (ε n) (δ n) (d n)) *
            ((M n).kernel ∘ₘ mixedIIDLaw (P n) (Q n) 0 n) A +
        ENNReal.ofReal (dpFiniteProfileDefect n (ε n) (δ n) (d n)) := by
  filter_upwards [hγne, hscale, eventually_gt_atTop (0 : ℕ)]
    with n hγne_n hscale_n hn
  intro A hA
  have hbase := mixedIID_record_event_le (P n) (Q n) (M n)
    (hM n) (hε n) (hδ n) A hA
  rw [hscale_n] at hbase
  rw [recordContractionFactor_eq_dpFiniteProfileFactor
    (by exact_mod_cast hn) (hε n) (hδ n) (hd n) hγne_n] at hbase
  rw [recordContractionDefect_eq_dpFiniteProfileDefect
    (by exact_mod_cast hn) (hε n) (hδ n) (hd n) hγne_n] at hbase
  exact hbase

/-- The moving-law bridge with the finite DP coordinates specialized to a
positive limiting share.  The scaling identity is an assumption on the actual
one-record laws, so this theorem does not infer a TV asymptotic from weak
convergence or from a model-specific CLT. -/
theorem mixedIID_record_contraction_profile_limit_of_tendsto
    (P Q : ℕ → Measure X) (M : ∀ n : ℕ, Mechanism X Z n)
    [hPprob : ∀ n, IsProbabilityMeasure (P n)]
    [hQprob : ∀ n, IsProbabilityMeasure (Q n)]
    {ε δ d : ℕ → ℝ} {κ₀ d₀ : ℝ}
    (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hd : ∀ n, 0 ≤ d n)
    (hκ₀ : 0 < κ₀)
    (hκ : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ₀))
    (hκne : ∀ᶠ n in atTop, dpKappa (ε n) (δ n) ≠ 0)
    (hdlim : Tendsto d atTop (𝓝 d₀))
    (hscale : ∀ᶠ n in atTop,
      (probabilityTV (P n) (Q n)).toReal =
        d n / dpTau n (ε n) (δ n))
    (μ_lim ν_lim : Measure Z)
    [IsProbabilityMeasure μ_lim] [IsProbabilityMeasure ν_lim]
    (hμ : Tendsto
      (fun n => probabilityTV
        ((M n).kernel ∘ₘ mixedIIDLaw (P n) (Q n) n n) μ_lim)
      atTop (𝓝 0))
    (hν : Tendsto
      (fun n => probabilityTV
        ((M n).kernel ∘ₘ mixedIIDLaw (P n) (Q n) 0 n) ν_lim)
      atTop (𝓝 0)) :
    ∀ A : Set Z, MeasurableSet A →
      μ_lim A ≤ profileFactor κ₀ d₀ * ν_lim A + profileDefect κ₀ d₀ := by
  have hprofile_pair :=
    dpFiniteProfile_factor_defect_tendsto_of_positive_share
      hκ₀ hκ hκne hdlim
  have hfactor : Tendsto
      (fun n => ENNReal.ofReal
        (dpFiniteProfileFactor n (ε n) (δ n) (d n))) atTop
      (𝓝 (profileFactor κ₀ d₀)) := by
    simpa [Function.comp_def] using (continuous_fst.tendsto
      (profileFactor κ₀ d₀, profileDefect κ₀ d₀)).comp hprofile_pair
  have hγne : ∀ᶠ n in atTop, dpGamma (ε n) (δ n) ≠ 0 := by
    filter_upwards [hκne] with n hn hγ
    exact hn (dpKappa_eq_zero_of_gamma_zero hγ)
  have hc : Tendsto
      (fun n => recordContractionFactor (ε n)
        (probabilityTV (P n) (Q n)).toReal ^ n) atTop
      (𝓝 (profileFactor κ₀ d₀)) := by
    apply hfactor.congr'
    filter_upwards [hscale, hγne, eventually_gt_atTop (0 : ℕ)]
      with n hscale_n hγ_n hn
    rw [hscale_n]
    exact (recordContractionFactor_eq_dpFiniteProfileFactor
      (by exact_mod_cast hn) (hε n) (hδ n) (hd n) hγ_n).symm
  have hdefect : Tendsto
      (fun n => ENNReal.ofReal
        (dpFiniteProfileDefect n (ε n) (δ n) (d n))) atTop
      (𝓝 (profileDefect κ₀ d₀)) := by
    simpa [Function.comp_def] using (continuous_snd.tendsto
      (profileFactor κ₀ d₀, profileDefect κ₀ d₀)).comp hprofile_pair
  have hb : Tendsto
      (fun n => recordContractionDefect (ε n) (δ n)
        (probabilityTV (P n) (Q n)).toReal n) atTop
      (𝓝 (profileDefect κ₀ d₀)) := by
    apply hdefect.congr'
    filter_upwards [hscale, hγne, eventually_gt_atTop (0 : ℕ)]
      with n hscale_n hγ_n hn
    rw [hscale_n]
    exact (recordContractionDefect_eq_dpFiniteProfileDefect
      (by exact_mod_cast hn) (hε n) (hδ n) (hd n) hγ_n).symm
  exact mixedIID_record_contraction_limit_of_tendsto
    P Q M hM hε hδ μ_lim ν_lim hμ hν hc hb
      (by simp [profileFactor])

/-! ### Weak-output continuity-set specialization -/

set_option maxHeartbeats 1000000 in
/-- The finite DP contraction bound also passes through weak limits on a fixed
continuity event.  This is weaker than the preceding TV theorem exactly in
the expected way: weak convergence is used only through the two displayed
null-frontier assumptions for `A`.  The numerical profile limit still needs
the local TV scaling and share hypotheses, so this adapter does not infer a
profile kernel or Borel-event closure from weak convergence alone. -/
theorem mixedIID_record_contraction_profile_event_le_of_weak_tendsto
    {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    [PseudoMetricSpace Z] [OpensMeasurableSpace Z]
    [HasOuterApproxClosed Z]
    (P Q : ℕ → Measure X) (M : ∀ n : ℕ, Mechanism X Z n)
    [hPprob : ∀ n, IsProbabilityMeasure (P n)]
    [hQprob : ∀ n, IsProbabilityMeasure (Q n)]
    {ε δ d : ℕ → ℝ} {κ₀ d₀ : ℝ}
    (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hd : ∀ n, 0 ≤ d n)
    (hκ₀ : 0 < κ₀)
    (hκ : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ₀))
    (hκne : ∀ᶠ n in atTop, dpKappa (ε n) (δ n) ≠ 0)
    (hdlim : Tendsto d atTop (𝓝 d₀))
    (hscale : ∀ᶠ n in atTop,
      (probabilityTV (P n) (Q n)).toReal =
        d n / dpTau n (ε n) (δ n))
    (μ_lim ν_lim : ProbabilityMeasure Z)
    (hμ : Tendsto (β := ProbabilityMeasure Z)
      (fun n => (⟨(M n).kernel ∘ₘ mixedIIDLaw (P n) (Q n) n n,
        by infer_instance⟩ : ProbabilityMeasure Z)) atTop (𝓝 μ_lim))
    (hν : Tendsto (β := ProbabilityMeasure Z)
      (fun n => (⟨(M n).kernel ∘ₘ mixedIIDLaw (P n) (Q n) 0 n,
        by infer_instance⟩ : ProbabilityMeasure Z)) atTop (𝓝 ν_lim))
    (A : Set Z) (hA : MeasurableSet A)
    (hμ_boundary : (μ_lim : Measure Z) (frontier A) = 0)
    (hν_boundary : (ν_lim : Measure Z) (frontier A) = 0) :
    (μ_lim : Measure Z) A ≤
      profileFactor κ₀ d₀ * (ν_lim : Measure Z) A +
        profileDefect κ₀ d₀ := by
  let μ : ℕ → ProbabilityMeasure Z := fun n =>
    ⟨(M n).kernel ∘ₘ mixedIIDLaw (P n) (Q n) n n, by infer_instance⟩
  let ν : ℕ → ProbabilityMeasure Z := fun n =>
    ⟨(M n).kernel ∘ₘ mixedIIDLaw (P n) (Q n) 0 n, by infer_instance⟩
  have hμ' : Tendsto μ atTop (𝓝 μ_lim) := by
    exact hμ
  have hν' : Tendsto ν atTop (𝓝 ν_lim) := by
    exact hν
  have hprofile_pair :=
    dpFiniteProfile_factor_defect_tendsto_of_positive_share
      hκ₀ hκ hκne hdlim
  have hc : Tendsto
      (fun n => recordContractionFactor (ε n)
        (probabilityTV (P n) (Q n)).toReal ^ n) atTop
      (𝓝 (profileFactor κ₀ d₀)) := by
    have hfactor : Tendsto
        (fun n => ENNReal.ofReal
          (dpFiniteProfileFactor n (ε n) (δ n) (d n))) atTop
        (𝓝 (profileFactor κ₀ d₀)) := by
      simpa [Function.comp_def] using (continuous_fst.tendsto
        (profileFactor κ₀ d₀, profileDefect κ₀ d₀)).comp hprofile_pair
    have hγne : ∀ᶠ n in atTop, dpGamma (ε n) (δ n) ≠ 0 := by
      filter_upwards [hκne] with n hn hγ
      exact hn (dpKappa_eq_zero_of_gamma_zero hγ)
    apply hfactor.congr'
    filter_upwards [hscale, hγne, eventually_gt_atTop (0 : ℕ)]
      with n hscale_n hγ_n hn
    rw [hscale_n]
    exact (recordContractionFactor_eq_dpFiniteProfileFactor
      (by exact_mod_cast hn) (hε n) (hδ n) (hd n) hγ_n).symm
  have hb : Tendsto
      (fun n => recordContractionDefect (ε n) (δ n)
        (probabilityTV (P n) (Q n)).toReal n) atTop
      (𝓝 (profileDefect κ₀ d₀)) := by
    have hdefect : Tendsto
        (fun n => ENNReal.ofReal
          (dpFiniteProfileDefect n (ε n) (δ n) (d n))) atTop
        (𝓝 (profileDefect κ₀ d₀)) := by
      simpa [Function.comp_def] using (continuous_snd.tendsto
        (profileFactor κ₀ d₀, profileDefect κ₀ d₀)).comp hprofile_pair
    have hγne : ∀ᶠ n in atTop, dpGamma (ε n) (δ n) ≠ 0 := by
      filter_upwards [hκne] with n hn hγ
      exact hn (dpKappa_eq_zero_of_gamma_zero hγ)
    apply hdefect.congr'
    filter_upwards [hscale, hγne, eventually_gt_atTop (0 : ℕ)]
      with n hscale_n hγ_n hn
    rw [hscale_n]
    exact (recordContractionDefect_eq_dpFiniteProfileDefect
      (by exact_mod_cast hn) (hε n) (hδ n) (hd n) hγ_n).symm
  have hbound :=
    measure_affine_le_of_null_frontier_of_weak_tendsto
      (P := ν) (Q := μ) (P_lim := ν_lim) (Q_lim := μ_lim)
      (hP := hν') (hQ := hμ') A hA hν_boundary hμ_boundary
      (c := fun n => recordContractionFactor (ε n)
        (probabilityTV (P n) (Q n)).toReal ^ n)
      (b := fun n => recordContractionDefect (ε n) (δ n)
        (probabilityTV (P n) (Q n)).toReal n)
      (c_lim := profileFactor κ₀ d₀)
      (b_lim := profileDefect κ₀ d₀) hc hb ENNReal.ofReal_ne_top (by
        intro n
        exact mixedIID_record_event_le (P n) (Q n) (M n)
          (hM n) (hε n) (hδ n) A hA)
  simpa [μ, ν] using hbound

/-! The zero-share endpoint is separate because the finite defect is
totalized at `κ = 0`.  The record scale must still be eventually nonzero for
the normalization `dₙ/(n γₙ)` to be meaningful. -/

theorem mixedIID_record_contraction_profile_limit_of_zero_share
    (P Q : ℕ → Measure X) (M : ∀ n : ℕ, Mechanism X Z n)
    [hPprob : ∀ n, IsProbabilityMeasure (P n)]
    [hQprob : ∀ n, IsProbabilityMeasure (Q n)]
    {ε δ d : ℕ → ℝ} {d₀ : ℝ}
    (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hd : ∀ n, 0 ≤ d n) (hd₀ : 0 ≤ d₀)
    (hκ : ∀ᶠ n in atTop, dpKappa (ε n) (δ n) = 0)
    (hγne : ∀ᶠ n in atTop, dpGamma (ε n) (δ n) ≠ 0)
    (hdlim : Tendsto d atTop (𝓝 d₀))
    (hscale : ∀ᶠ n in atTop,
      (probabilityTV (P n) (Q n)).toReal =
        d n / dpTau n (ε n) (δ n))
    (μ_lim ν_lim : Measure Z)
    [IsProbabilityMeasure μ_lim] [IsProbabilityMeasure ν_lim]
    (hμ : Tendsto
      (fun n => probabilityTV
        ((M n).kernel ∘ₘ mixedIIDLaw (P n) (Q n) n n) μ_lim)
      atTop (𝓝 0))
    (hν : Tendsto
      (fun n => probabilityTV
        ((M n).kernel ∘ₘ mixedIIDLaw (P n) (Q n) 0 n) ν_lim)
      atTop (𝓝 0)) :
    ∀ A : Set Z, MeasurableSet A →
      μ_lim A ≤ profileFactor 0 d₀ * ν_lim A + profileDefect 0 d₀ := by
  have hfactor_real : Tendsto
      (fun n => dpFiniteProfileFactor n (ε n) (δ n) (d n)) atTop
      (𝓝 (1 : ℝ)) := by
    apply (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).congr'
    filter_upwards [hκ] with n hn
    simp [dpFiniteProfileFactor, finiteProfileFactor, hn]
  have hfactor : Tendsto
      (fun n => ENNReal.ofReal
        (dpFiniteProfileFactor n (ε n) (δ n) (d n))) atTop
      (𝓝 (1 : ℝ≥0∞)) := by
    convert (ENNReal.continuous_ofReal.tendsto (1 : ℝ)).comp hfactor_real using 1
    ext n
    rfl
    simp
  have hdefect_real : Tendsto
      (fun n => dpFiniteProfileDefect n (ε n) (δ n) (d n)) atTop
      (𝓝 d₀) := by
    apply hdlim.congr'
    filter_upwards [hκ] with n hn
    simp [dpFiniteProfileDefect, hn]
  have hdefect : Tendsto
      (fun n => ENNReal.ofReal
        (dpFiniteProfileDefect n (ε n) (δ n) (d n))) atTop
      (𝓝 (ENNReal.ofReal d₀)) := by
    exact (ENNReal.continuous_ofReal.tendsto d₀).comp hdefect_real
  have hc : Tendsto
      (fun n => recordContractionFactor (ε n)
        (probabilityTV (P n) (Q n)).toReal ^ n) atTop
      (𝓝 (1 : ℝ≥0∞)) := by
    apply hfactor.congr'
    filter_upwards [hscale, hγne, eventually_gt_atTop (0 : ℕ)]
      with n hscale_n hγ_n hn
    rw [hscale_n]
    exact (recordContractionFactor_eq_dpFiniteProfileFactor
      (by exact_mod_cast hn) (hε n) (hδ n) (hd n) hγ_n).symm
  have hb : Tendsto
      (fun n => recordContractionDefect (ε n) (δ n)
        (probabilityTV (P n) (Q n)).toReal n) atTop
      (𝓝 (ENNReal.ofReal d₀)) := by
    apply hdefect.congr'
    filter_upwards [hscale, hγne, eventually_gt_atTop (0 : ℕ)]
      with n hscale_n hγ_n hn
    rw [hscale_n]
    exact (recordContractionDefect_eq_dpFiniteProfileDefect
      (by exact_mod_cast hn) (hε n) (hδ n) (hd n) hγ_n).symm
  have hbound := mixedIID_record_contraction_limit_of_tendsto
    P Q M hM hε hδ μ_lim ν_lim hμ hν hc hb (by simp)
  simpa [profileFactor_zero, profileDefect_zero hd₀] using hbound

/-! ### Profile-kernel moving-input specialization -/

/-
The finite contraction theorem is often used after a finite experiment has
already been coupled to a candidate profile kernel.  The following adapter
keeps that coupling as an explicit total-variation hypothesis.  In
particular, it does not identify weak convergence of the finite experiment
with convergence to the profile kernel.
-/

/-- A moving finite-profile contraction remains a profile-kernel event bound
when its two finite output laws are TV-close to a profile kernel evaluated at
converging inputs. -/
theorem mixedIID_record_contraction_profile_event_le_of_tendsto
    {X E Z : Type*} [MeasurableSpace X] [MeasurableSpace E]
    [MeasurableSpace Z] [PseudoMetricSpace E]
    {κ₀ d₀ : ℝ} (K : ProfileKernel κ₀ E Z)
    (P Q : ℕ → Measure X) (M : ∀ n : ℕ, Mechanism X Z n)
    [hPprob : ∀ n, IsProbabilityMeasure (P n)]
    [hQprob : ∀ n, IsProbabilityMeasure (Q n)]
    {ε δ d : ℕ → ℝ}
    (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hd : ∀ n, 0 ≤ d n)
    (hκ₀ : 0 < κ₀) (hκ₀1 : κ₀ ≤ 1)
    (hκ : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ₀))
    (hκne : ∀ᶠ n in atTop, dpKappa (ε n) (δ n) ≠ 0)
    (hdlim : Tendsto d atTop (𝓝 d₀))
    (hscale : ∀ᶠ n in atTop,
      (probabilityTV (P n) (Q n)).toReal = d n / dpTau n (ε n) (δ n))
    (x y : ℕ → E) (x_lim y_lim : E)
    (hx : Tendsto x atTop (𝓝 x_lim))
    (hy : Tendsto y atTop (𝓝 y_lim))
    (hμ : Tendsto
      (fun n => probabilityTV
        ((M n).kernel ∘ₘ mixedIIDLaw (P n) (Q n) n n)
        (K.kernel (x n))) atTop (𝓝 0))
    (hν : Tendsto
      (fun n => probabilityTV
        ((M n).kernel ∘ₘ mixedIIDLaw (P n) (Q n) 0 n)
        (K.kernel (y n))) atTop (𝓝 0)) :
    ∀ A : Set Z, MeasurableSet A →
      K.kernel x_lim A ≤ profileFactor κ₀ d₀ * K.kernel y_lim A +
        profileDefect κ₀ d₀ := by
  have hμ_profile := K.probabilityTV_tendsto_zero_of_tendsto
    hκ₀.le hκ₀1 x x_lim hx
  have hν_profile := K.probabilityTV_tendsto_zero_of_tendsto
    hκ₀.le hκ₀1 y y_lim hy
  have hμ_sum : Tendsto
      (fun n => probabilityTV
        ((M n).kernel ∘ₘ mixedIIDLaw (P n) (Q n) n n)
        (K.kernel (x n)) +
        probabilityTV (K.kernel (x n)) (K.kernel x_lim)) atTop (𝓝 0) := by
    simpa only [zero_add] using hμ.add hμ_profile
  have hμ_lim : Tendsto
      (fun n => probabilityTV
        ((M n).kernel ∘ₘ mixedIIDLaw (P n) (Q n) n n)
        (K.kernel x_lim)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (f := fun n => probabilityTV
        ((M n).kernel ∘ₘ mixedIIDLaw (P n) (Q n) n n)
        (K.kernel x_lim)) tendsto_const_nhds hμ_sum ?_ ?_
    · intro n
      exact bot_le
    · intro n
      exact probabilityTV_triangle _ _ _
  have hν_sum : Tendsto
      (fun n => probabilityTV
        ((M n).kernel ∘ₘ mixedIIDLaw (P n) (Q n) 0 n)
        (K.kernel (y n)) +
        probabilityTV (K.kernel (y n)) (K.kernel y_lim)) atTop (𝓝 0) := by
    simpa only [zero_add] using hν.add hν_profile
  have hν_lim : Tendsto
      (fun n => probabilityTV
        ((M n).kernel ∘ₘ mixedIIDLaw (P n) (Q n) 0 n)
        (K.kernel y_lim)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (f := fun n => probabilityTV
        ((M n).kernel ∘ₘ mixedIIDLaw (P n) (Q n) 0 n)
        (K.kernel y_lim)) tendsto_const_nhds hν_sum ?_ ?_
    · intro n
      exact bot_le
    · intro n
      exact probabilityTV_triangle _ _ _
  exact mixedIID_record_contraction_profile_limit_of_tendsto
    P Q M hM hε hδ hd hκ₀ hκ hκne hdlim hscale
    (K.kernel x_lim) (K.kernel y_lim) hμ_lim hν_lim

/-! ### Varying profile-kernel adapter -/

/-- A finite DP contraction bound can be coupled to a profile-kernel sequence
whose profile parameter varies with the sample size.  TV convergence of the
finite output laws to the moving profile inputs, together with TV convergence
of the profile kernels at the two limiting inputs, is enough to invoke the
finite profile limit.  The profile modulus supplies the missing movement from
`x n` to `x_lim` and from `y n` to `y_lim`; no weak convergence or
projective-limit construction is inferred. -/
theorem mixedIID_record_contraction_profile_event_le_of_varying_profile_kernel
    {X E Z : Type*} [MeasurableSpace X] [MeasurableSpace E]
    [MeasurableSpace Z] [PseudoMetricSpace E]
    {κ : ℕ → ℝ} {κ₀ d₀ : ℝ}
    (K : ∀ n, ProfileKernel (κ n) E Z)
    (K_lim : ProfileKernel κ₀ E Z)
    (P Q : ℕ → Measure X) (M : ∀ n, Mechanism X Z n)
    [hPprob : ∀ n, IsProbabilityMeasure (P n)]
    [hQprob : ∀ n, IsProbabilityMeasure (Q n)]
    {ε δ d : ℕ → ℝ}
    (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hd : ∀ n, 0 ≤ d n)
    (hκ₀ : 0 < κ₀)
    (hκ : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ₀))
    (hκne : ∀ᶠ n in atTop, dpKappa (ε n) (δ n) ≠ 0)
    (hdlim : Tendsto d atTop (𝓝 d₀))
    (hscale : ∀ᶠ n in atTop,
      (probabilityTV (P n) (Q n)).toReal =
        d n / dpTau n (ε n) (δ n))
    (hκ_nonneg : ∀ n, 0 ≤ κ n) (hκ_le_one : ∀ n, κ n ≤ 1)
    (x y : ℕ → E) (x_lim y_lim : E)
    (hx : Tendsto x atTop (𝓝 x_lim))
    (hy : Tendsto y atTop (𝓝 y_lim))
    (hμ : Tendsto
      (fun n => probabilityTV
        ((M n).kernel ∘ₘ mixedIIDLaw (P n) (Q n) n n)
        ((K n).kernel (x n))) atTop (𝓝 0))
    (hν : Tendsto
      (fun n => probabilityTV
        ((M n).kernel ∘ₘ mixedIIDLaw (P n) (Q n) 0 n)
        ((K n).kernel (y n))) atTop (𝓝 0))
    (hμ_fixed : Tendsto
      (fun n => probabilityTV ((K n).kernel x_lim) (K_lim.kernel x_lim)) atTop
      (𝓝 0))
    (hν_fixed : Tendsto
      (fun n => probabilityTV ((K n).kernel y_lim) (K_lim.kernel y_lim)) atTop
      (𝓝 0)) :
    ∀ A : Set Z, MeasurableSet A →
      K_lim.kernel x_lim A ≤
        profileFactor κ₀ d₀ * K_lim.kernel y_lim A +
          profileDefect κ₀ d₀ := by
  have hμ_move :=
    ProfileKernel.probabilityTV_tendsto_zero_of_varying_kernel_moving_input
      K K_lim hκ_nonneg hκ_le_one x x_lim hx hμ_fixed
  have hν_move :=
    ProfileKernel.probabilityTV_tendsto_zero_of_varying_kernel_moving_input
      K K_lim hκ_nonneg hκ_le_one y y_lim hy hν_fixed
  have hμ_lim : Tendsto
      (fun n => probabilityTV
        ((M n).kernel ∘ₘ mixedIIDLaw (P n) (Q n) n n)
        (K_lim.kernel x_lim)) atTop (𝓝 0) := by
    have hsum : Tendsto
        (fun n => probabilityTV
          ((M n).kernel ∘ₘ mixedIIDLaw (P n) (Q n) n n)
          ((K n).kernel (x n)) +
          probabilityTV ((K n).kernel (x n)) (K_lim.kernel x_lim)) atTop
        (𝓝 0) := by
      simpa only [zero_add] using hμ.add hμ_move
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (f := fun n => probabilityTV
        ((M n).kernel ∘ₘ mixedIIDLaw (P n) (Q n) n n)
        (K_lim.kernel x_lim)) tendsto_const_nhds hsum ?_ ?_
    · intro n
      exact bot_le
    · intro n
      exact probabilityTV_triangle _ _ _
  have hν_lim : Tendsto
      (fun n => probabilityTV
        ((M n).kernel ∘ₘ mixedIIDLaw (P n) (Q n) 0 n)
        (K_lim.kernel y_lim)) atTop (𝓝 0) := by
    have hsum : Tendsto
        (fun n => probabilityTV
          ((M n).kernel ∘ₘ mixedIIDLaw (P n) (Q n) 0 n)
          ((K n).kernel (y n)) +
          probabilityTV ((K n).kernel (y n)) (K_lim.kernel y_lim)) atTop
        (𝓝 0) := by
      simpa only [zero_add] using hν.add hν_move
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (f := fun n => probabilityTV
        ((M n).kernel ∘ₘ mixedIIDLaw (P n) (Q n) 0 n)
        (K_lim.kernel y_lim)) tendsto_const_nhds hsum ?_ ?_
    · intro n
      exact bot_le
    · intro n
      exact probabilityTV_triangle _ _ _
  exact mixedIID_record_contraction_profile_limit_of_tendsto
    P Q M hM hε hδ hd hκ₀ hκ hκne hdlim hscale
    (K_lim.kernel x_lim) (K_lim.kernel y_lim) hμ_lim hν_lim

/-- The actual finite budget profile converges on the entire closed share
interval, including arbitrary interleaving at the zero-share endpoint. -/
theorem dpFiniteProfile_factor_defect_tendsto
    {ε δ d : ℕ → ℝ} {κ₀ d₀ : ℝ}
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hdnonneg : ∀ᶠ n in atTop, 0 ≤ d n)
    (hκ : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ₀))
    (hd : Tendsto d atTop (𝓝 d₀)) :
    Tendsto (fun n =>
      (ENNReal.ofReal (dpFiniteProfileFactor n (ε n) (δ n) (d n)),
       ENNReal.ofReal (dpFiniteProfileDefect n (ε n) (δ n) (d n))))
      atTop (𝓝 (profileFactor κ₀ d₀, profileDefect κ₀ d₀)) := by
  have hbounds : ∀ᶠ n in atTop,
      0 ≤ dpKappa (ε n) (δ n) ∧ dpKappa (ε n) (δ n) ≤ 1 := by
    apply Eventually.of_forall
    intro n
    by_cases hγ : dpGamma (ε n) (δ n) = 0
    · rw [dpKappa_eq_zero_of_gamma_zero hγ]
      norm_num
    · exact ⟨dpKappa_nonneg_of_ne_zero (hε n) (hδ n) hγ,
        dpKappa_le_one_of_ne_zero (hε n) (hδ n) hγ⟩
  have hf := ENNReal.tendsto_ofReal (finiteProfileFactor_tendsto hκ hd)
  have hb := ENNReal.tendsto_ofReal (finiteProfileDefect_tendsto hκ hd hbounds hdnonneg)
  exact hf.prodMk_nhds hb

/-- Actual record-contraction coefficients converge to the limiting profile
from scaled one-record distances, throughout the closed share interval. -/
theorem dpRecordContraction_factor_defect_tendsto
    {ε δ p : ℕ → ℝ} {κ₀ d₀ : ℝ}
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n) (hp : ∀ n, 0 ≤ p n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hκ : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ₀))
    (hd : Tendsto (fun n => dpTau n (ε n) (δ n) * p n) atTop (𝓝 d₀)) :
    Tendsto (fun n =>
      (recordContractionFactor (ε n) (p n) ^ n,
       recordContractionDefect (ε n) (δ n) (p n) n))
      atTop (𝓝 (profileFactor κ₀ d₀, profileDefect κ₀ d₀)) := by
  let d : ℕ → ℝ := fun n => dpTau n (ε n) (δ n) * p n
  have hdnonneg (n : ℕ) : 0 ≤ d n := mul_nonneg (dpTau_nonneg n (hε n) (hδ n)) (hp n)
  have hh := dpFiniteProfile_factor_defect_tendsto hε hδ (Eventually.of_forall hdnonneg) hκ hd
  have hγ := dpGamma_eventually_ne_zero_of_dpTau_tendsto_atTop ε δ hε hδ hτ
  apply hh.congr'
  filter_upwards [hγ, eventually_gt_atTop (0 : ℕ)] with n hγn hn
  have hτn := (dpTau_pos_of_pos hn (hε n) (hδ n) hγn).ne'
  have he : d n / dpTau n (ε n) (δ n) = p n := by dsimp [d]; field_simp
  have hf := recordContractionFactor_eq_dpFiniteProfileFactor
    (d := d n) (by exact_mod_cast hn) (hε n) (hδ n) (hdnonneg n) hγn
  have hb := recordContractionDefect_eq_dpFiniteProfileDefect
    (d := d n) (by exact_mod_cast hn) (hε n) (hδ n) (hdnonneg n) hγn
  rw [he] at hf hb
  exact Prod.ext hf.symm hb.symm

end FormalDP
