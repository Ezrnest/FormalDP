import FormalDP.Papers.PreciseEfficiency.LowerBounds.DP.TangentPair

/-! Moving-window minimax bounds for one central tangent, including zero share. -/

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal RealInnerProductSpace Topology

namespace FormalDP
namespace CentralL1DensityModel

/-! ### Central tangent pair to a moving-window minimax liminf -/

/-- A central `L¹` local line supplies a concrete sequence-level lower bound
for the moving-window DP minimax problem once its finite pair coordinates have
the stated limits.  The window is expressed in the original parameter space;
the theorem pulls it back to the scalar local-line coordinate before applying
the generic pair assembly.  The TV normalization and finite-share hypotheses
are explicit, so this theorem does not infer a profile limit from weak
convergence or construct a full tangent-space kernel.

The finite scaled separation `S` is assumed finite because the ENNReal
multiplication limit used below is otherwise not continuous at a possible
`0 * ∞` endpoint. -/
theorem approxDPMinimaxRisk_liminf_ge_centralL1_tangent_pair
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℕ} {U : Set (E p)}
    (M : CentralL1DensityModel μ U) (h : E p)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (ε δ : ℕ → ℝ) (t d : ℕ → ℝ) (T : ℕ → Set (E p))
    (κ₀ d₀ : ℝ) (S : ℝ≥0∞)
    (ht : Tendsto t atTop (𝓝[≠] (0 : ℝ)))
    (ha : ∀ᶠ n in atTop, M.localLinePoint h (t n) ∈ T n)
    (hb : ∀ᶠ n in atTop, M.center ∈ T n)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hd : ∀ n, 0 ≤ d n)
    (hκ₀ : 0 < κ₀)
    (hκ : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ₀))
    (hκne : ∀ᶠ n in atTop, dpKappa (ε n) (δ n) ≠ 0)
    (hdlim : Tendsto d atTop (𝓝 d₀))
    (hTV : ∀ᶠ n in atTop,
      (probabilityTV (M.localLineLaw h (t n)) M.centerLaw).toReal =
        d n / dpTau n (ε n) (δ n))
    (hS : S ≠ ∞)
    (hsep : Tendsto (fun n =>
      ENNReal.ofReal (dpSigmaSq n (ε n) (δ n)) *
        ENNReal.ofReal (t n ^ 2 * (⟪h, W h⟫ / 8))) atTop (𝓝 S)) :
    S * (1 - ENNReal.ofReal (dpProfilePhi κ₀ d₀)) ≤
      liminf (fun n => ENNReal.ofReal (dpSigmaSq n (ε n) (δ n)) *
        approxDPMinimaxRisk (fun s => M.localLineLaw h s)
          (fun s => M.localLinePoint h s) n (ε n) (δ n) W
          ({s | M.localLinePoint h s ∈ T n})) atTop := by
  have hzero : M.localLinePoint h 0 = M.center := by
    simp [localLinePoint, localParameterLine, M.center_mem]
  have hline : ∀ᶠ n in atTop,
      M.localLinePoint h (t n) = M.center + t n • h := by
    exact ht.eventually ((M.parameterLine_eventually_eq h).filter_mono
      nhdsWithin_le_nhds)
  let lineWindow : ℕ → Set ℝ := fun n =>
    {s | M.localLinePoint h s ∈ T n}
  have hlineWindow : ∀ᶠ n in atTop, t n ∈ lineWindow n := by
    filter_upwards [ha] with n hn
    exact hn
  have hcenterWindow : ∀ᶠ n in atTop, (0 : ℝ) ∈ lineWindow n := by
    filter_upwards [hb] with n hn
    simpa [lineWindow, hzero] using hn
  have hsep' : Tendsto (fun n =>
      ENNReal.ofReal (dpSigmaSq n (ε n) (δ n)) *
        ENNReal.ofReal (⟪M.localLinePoint h (t n) - M.localLinePoint h 0,
          W (M.localLinePoint h (t n) - M.localLinePoint h 0)⟫ / 8))
      atTop (𝓝 S) := by
    apply hsep.congr'
    filter_upwards [hline] with n hn
    rw [hzero, hn]
    have hquad :
        ⟪M.center + t n • h - M.center,
          W (M.center + t n • h - M.center)⟫ / 8 =
          t n ^ 2 * (⟪h, W h⟫ / 8) := by
      simp only [add_sub_cancel_left]
      rw [map_smul]
      simp only [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
      ring
    rw [hquad]
  have hγne : ∀ᶠ n in atTop, dpGamma (ε n) (δ n) ≠ 0 := by
    filter_upwards [hκne] with n hn hγ
    exact hn (dpKappa_eq_zero_of_gamma_zero hγ)
  let c : ℕ → ℝ := fun n =>
    (recordContractionFactor (ε n)
        (probabilityTV (M.localLineLaw h (t n)) M.centerLaw).toReal ^ n).toReal - 1 +
      (recordContractionDefect (ε n) (δ n)
        (probabilityTV (M.localLineLaw h (t n)) M.centerLaw).toReal n).toReal
  let b : ℕ → ℝ := fun n =>
    dpFiniteProfileFactor n (ε n) (δ n) (d n) - 1 +
      dpFiniteProfileDefect n (ε n) (δ n) (d n)
  have hcb : ∀ᶠ n in atTop, c n = b n := by
    filter_upwards [hTV, hγne, eventually_gt_atTop (0 : ℕ)]
      with n htv hγ hn
    dsimp [c, b]
    rw [htv,
      recordContractionFactor_eq_dpFiniteProfileFactor
        (by exact_mod_cast hn) (hε n) (hδ n) (hd n) hγ,
      recordContractionDefect_eq_dpFiniteProfileDefect
        (by exact_mod_cast hn) (hε n) (hδ n) (hd n) hγ]
    have hk : 0 ≤ dpKappa (ε n) (δ n) :=
      dpKappa_nonneg_of_ne_zero (hε n) (hδ n) hγ
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
    have hfactor : 0 ≤ dpFiniteProfileFactor n (ε n) (δ n) (d n) := by
      unfold dpFiniteProfileFactor finiteProfileFactor
      apply pow_nonneg
      have hterm : 0 ≤ dpKappa (ε n) (δ n) * d n / (n : ℝ) :=
        div_nonneg (mul_nonneg hk (hd n)) hn0.le
      positivity
    have hdefect : 0 ≤ dpFiniteProfileDefect n (ε n) (δ n) (d n) := by
      by_cases hk0 : dpKappa (ε n) (δ n) = 0
      · simp [dpFiniteProfileDefect, finiteProfileDefect, hk0, hd n]
      · rw [dpFiniteProfileDefect_eq_of_share_ne_zero hk0]
        have hk1 := dpKappa_le_one_of_ne_zero (hε n) (hδ n) hγ
        exact mul_nonneg
          (div_nonneg (sub_nonneg.mpr hk1) hk)
          (sub_nonneg.mpr (by
            unfold dpFiniteProfileFactor finiteProfileFactor
            have hterm : 0 ≤ dpKappa (ε n) (δ n) * d n / (n : ℝ) :=
              div_nonneg (mul_nonneg hk (hd n)) hn0.le
            exact one_le_pow₀ (by linarith)))
    simp only [ENNReal.toReal_ofReal hfactor, ENNReal.toReal_ofReal hdefect]
  have hbnd : Tendsto b atTop (𝓝 (dpProfilePhi κ₀ d₀)) := by
    have hbnd' := dpFiniteProfileBound_tendsto_of_eventually_ne_zero
      (κ₀ := κ₀) (d₀ := d₀) hκ₀.ne' hκ hdlim hκne
    rw [dpProfilePhi_eq_exp_sub_one_div hκ₀]
    convert hbnd' using 1
    field_simp [hκ₀.ne']
    ring
  have hbc : ∀ᶠ n in atTop, b n = c n := hcb.mono fun n hn => hn.symm
  have hc_toReal : Tendsto (fun n => ENNReal.ofReal (c n)) atTop
      (𝓝 (ENNReal.ofReal (dpProfilePhi κ₀ d₀))) := by
    exact ENNReal.tendsto_ofReal (hbnd.congr' hbc)
  have hloss : Tendsto (fun n => 1 - ENNReal.ofReal (c n)) atTop
      (𝓝 (1 - ENNReal.ofReal (dpProfilePhi κ₀ d₀))) := by
    have hp := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ≥0∞)) atTop
      (𝓝 1)).prodMk_nhds hc_toReal
    convert (ENNReal.tendsto_sub (Or.inl ENNReal.one_ne_top)).comp hp using 1
    rfl
  have hpair : Tendsto (fun n =>
      ENNReal.ofReal (dpSigmaSq n (ε n) (δ n)) *
        (ENNReal.ofReal (⟪M.localLinePoint h (t n) - M.localLinePoint h 0,
          W (M.localLinePoint h (t n) - M.localLinePoint h 0)⟫ / 8) *
          (1 - ENNReal.ofReal (c n)))) atTop
      (𝓝 (S * (1 - ENNReal.ofReal (dpProfilePhi κ₀ d₀)))) := by
    have hp := (ENNReal.tendsto_mul
      (a := S) (b := 1 - ENNReal.ofReal (dpProfilePhi κ₀ d₀))
      (Or.inr (ENNReal.sub_ne_top ENNReal.one_ne_top)) (Or.inr hS)).comp
      (hsep'.prodMk_nhds hloss)
    simpa [Function.comp_def, mul_assoc] using hp
  have hlawzero : M.localLineLaw h 0 = M.centerLaw := by
    simp [localLineLaw, centerLaw, localParameterLine, M.center_mem]
  apply approxDPMinimaxRisk_liminf_ge_recordContraction_pair_sequence
    (P := fun s => M.localLineLaw h s)
    (target := fun s => M.localLinePoint h s)
    (W := W) hW ε δ t (fun _ => 0) lineWindow hlineWindow hcenterWindow hε hδ
  simpa only [hlawzero, hzero, c] using hpair

/-! ### Zero-share endpoint -/


/-- The same central tangent-pair lower bound at the `κ = 0` endpoint.
Here the finite profile share is eventually zero, while the record scale
`γ` remains nonzero so that the normalized TV coordinate is meaningful. -/
theorem approxDPMinimaxRisk_liminf_ge_centralL1_tangent_pair_zero_share
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℕ} {U : Set (E p)}
    (M : CentralL1DensityModel μ U) (h : E p)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (ε δ : ℕ → ℝ) (t d : ℕ → ℝ) (T : ℕ → Set (E p))
    (d₀ : ℝ) (S : ℝ≥0∞)
    (ht : Tendsto t atTop (𝓝[≠] (0 : ℝ)))
    (ha : ∀ᶠ n in atTop, M.localLinePoint h (t n) ∈ T n)
    (hb : ∀ᶠ n in atTop, M.center ∈ T n)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hd : ∀ n, 0 ≤ d n)
    (hκ : ∀ᶠ n in atTop, dpKappa (ε n) (δ n) = 0)
    (hγne : ∀ᶠ n in atTop, dpGamma (ε n) (δ n) ≠ 0)
    (hdlim : Tendsto d atTop (𝓝 d₀))
    (hTV : ∀ᶠ n in atTop,
      (probabilityTV (M.localLineLaw h (t n)) M.centerLaw).toReal =
        d n / dpTau n (ε n) (δ n))
    (hS : S ≠ ∞)
    (hsep : Tendsto (fun n =>
      ENNReal.ofReal (dpSigmaSq n (ε n) (δ n)) *
        ENNReal.ofReal (t n ^ 2 * (⟪h, W h⟫ / 8))) atTop (𝓝 S)) :
    S * (1 - ENNReal.ofReal (dpProfilePhi 0 d₀)) ≤
      liminf (fun n => ENNReal.ofReal (dpSigmaSq n (ε n) (δ n)) *
        approxDPMinimaxRisk (fun s => M.localLineLaw h s)
          (fun s => M.localLinePoint h s) n (ε n) (δ n) W
          ({s | M.localLinePoint h s ∈ T n})) atTop := by
  have hzero : M.localLinePoint h 0 = M.center := by
    simp [localLinePoint, localParameterLine, M.center_mem]
  have hline : ∀ᶠ n in atTop,
      M.localLinePoint h (t n) = M.center + t n • h := by
    exact ht.eventually ((M.parameterLine_eventually_eq h).filter_mono
      nhdsWithin_le_nhds)
  let lineWindow : ℕ → Set ℝ := fun n =>
    {s | M.localLinePoint h s ∈ T n}
  have hlineWindow : ∀ᶠ n in atTop, t n ∈ lineWindow n := by
    filter_upwards [ha] with n hn
    exact hn
  have hcenterWindow : ∀ᶠ n in atTop, (0 : ℝ) ∈ lineWindow n := by
    filter_upwards [hb] with n hn
    simpa [lineWindow, hzero] using hn
  have hsep' : Tendsto (fun n =>
      ENNReal.ofReal (dpSigmaSq n (ε n) (δ n)) *
        ENNReal.ofReal (⟪M.localLinePoint h (t n) - M.localLinePoint h 0,
          W (M.localLinePoint h (t n) - M.localLinePoint h 0)⟫ / 8))
      atTop (𝓝 S) := by
    apply hsep.congr'
    filter_upwards [hline] with n hn
    rw [hzero, hn]
    have hquad :
        ⟪M.center + t n • h - M.center,
          W (M.center + t n • h - M.center)⟫ / 8 =
          t n ^ 2 * (⟪h, W h⟫ / 8) := by
      simp only [add_sub_cancel_left]
      rw [map_smul]
      simp only [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
      ring
    rw [hquad]
  let c : ℕ → ℝ := fun n =>
    (recordContractionFactor (ε n)
        (probabilityTV (M.localLineLaw h (t n)) M.centerLaw).toReal ^ n).toReal - 1 +
      (recordContractionDefect (ε n) (δ n)
        (probabilityTV (M.localLineLaw h (t n)) M.centerLaw).toReal n).toReal
  let b : ℕ → ℝ := fun n =>
    dpFiniteProfileFactor n (ε n) (δ n) (d n) - 1 +
      dpFiniteProfileDefect n (ε n) (δ n) (d n)
  have hcb : ∀ᶠ n in atTop, c n = b n := by
    filter_upwards [hTV, hγne, eventually_gt_atTop (0 : ℕ)]
      with n htv hγ hn
    dsimp [c, b]
    rw [htv,
      recordContractionFactor_eq_dpFiniteProfileFactor
        (by exact_mod_cast hn) (hε n) (hδ n) (hd n) hγ,
      recordContractionDefect_eq_dpFiniteProfileDefect
        (by exact_mod_cast hn) (hε n) (hδ n) (hd n) hγ]
    have hk : 0 ≤ dpKappa (ε n) (δ n) :=
      dpKappa_nonneg_of_ne_zero (hε n) (hδ n) hγ
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
    have hfactor : 0 ≤ dpFiniteProfileFactor n (ε n) (δ n) (d n) := by
      unfold dpFiniteProfileFactor finiteProfileFactor
      apply pow_nonneg
      have hterm : 0 ≤ dpKappa (ε n) (δ n) * d n / (n : ℝ) :=
        div_nonneg (mul_nonneg hk (hd n)) hn0.le
      positivity
    have hdefect : 0 ≤ dpFiniteProfileDefect n (ε n) (δ n) (d n) := by
      by_cases hk0 : dpKappa (ε n) (δ n) = 0
      · simp [dpFiniteProfileDefect, finiteProfileDefect, hk0, hd n]
      · rw [dpFiniteProfileDefect_eq_of_share_ne_zero hk0]
        have hk1 := dpKappa_le_one_of_ne_zero (hε n) (hδ n) hγ
        exact mul_nonneg
          (div_nonneg (sub_nonneg.mpr hk1) hk)
          (sub_nonneg.mpr (by
            unfold dpFiniteProfileFactor finiteProfileFactor
            have hterm : 0 ≤ dpKappa (ε n) (δ n) * d n / (n : ℝ) :=
              div_nonneg (mul_nonneg hk (hd n)) hn0.le
            exact one_le_pow₀ (by linarith)))
    simp only [ENNReal.toReal_ofReal hfactor, ENNReal.toReal_ofReal hdefect]
  have hbnd : Tendsto b atTop (𝓝 (dpProfilePhi 0 d₀)) := by
    have hz : dpProfilePhi 0 d₀ = d₀ := by
      simp [dpProfilePhi]
    rw [hz]
    exact dpFiniteProfileBound_tendsto_of_zero_share hκ hdlim
  have hbc : ∀ᶠ n in atTop, b n = c n := hcb.mono fun n hn => hn.symm
  have hc_toReal : Tendsto (fun n => ENNReal.ofReal (c n)) atTop
      (𝓝 (ENNReal.ofReal (dpProfilePhi 0 d₀))) := by
    exact ENNReal.tendsto_ofReal (hbnd.congr' hbc)
  have hloss : Tendsto (fun n => 1 - ENNReal.ofReal (c n)) atTop
      (𝓝 (1 - ENNReal.ofReal (dpProfilePhi 0 d₀))) := by
    have hp := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ≥0∞)) atTop
      (𝓝 1)).prodMk_nhds hc_toReal
    convert (ENNReal.tendsto_sub (Or.inl ENNReal.one_ne_top)).comp hp using 1
    rfl
  have hpair : Tendsto (fun n =>
      ENNReal.ofReal (dpSigmaSq n (ε n) (δ n)) *
        (ENNReal.ofReal (⟪M.localLinePoint h (t n) - M.localLinePoint h 0,
          W (M.localLinePoint h (t n) - M.localLinePoint h 0)⟫ / 8) *
          (1 - ENNReal.ofReal (c n)))) atTop
      (𝓝 (S * (1 - ENNReal.ofReal (dpProfilePhi 0 d₀)))) := by
    have hp := (ENNReal.tendsto_mul
      (a := S) (b := 1 - ENNReal.ofReal (dpProfilePhi 0 d₀))
      (Or.inr (ENNReal.sub_ne_top ENNReal.one_ne_top)) (Or.inr hS)).comp
      (hsep'.prodMk_nhds hloss)
    simpa [Function.comp_def, mul_assoc] using hp
  have hlawzero : M.localLineLaw h 0 = M.centerLaw := by
    simp [localLineLaw, centerLaw, localParameterLine, M.center_mem]
  apply approxDPMinimaxRisk_liminf_ge_recordContraction_pair_sequence
    (P := fun s => M.localLineLaw h s)
    (target := fun s => M.localLinePoint h s)
    (W := W) hW ε δ t (fun _ => 0) lineWindow hlineWindow hcenterWindow hε hδ
  simpa only [hlawzero, hzero, c] using hpair

/-! ### Lifting a tangent line to the original parameter domain -/

/- A central tangent pair lower bound for the full model parameter domain.
The preceding line theorem is reused after the generic precomposition
comparison; the image of the local line is represented as a subset of the
original risk window, so the privacy class remains globally quantified. -/
theorem approxDPMinimaxRisk_liminf_ge_centralL1_tangent_pair_full
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℕ} {U : Set (E p)}
    (M : CentralL1DensityModel μ U) (h : E p)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (ε δ : ℕ → ℝ) (t d : ℕ → ℝ) (T : ℕ → Set U)
    (κ₀ d₀ : ℝ) (S : ℝ≥0∞)
    (ht : Tendsto t atTop (𝓝[≠] (0 : ℝ)))
    (ha : ∀ᶠ n in atTop,
      localParameterLine ⟨M.center, M.center_mem⟩ h (t n) ∈ T n)
    (hb : ∀ᶠ n in atTop,
      (⟨M.center, M.center_mem⟩ : U) ∈ T n)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hd : ∀ n, 0 ≤ d n)
    (hκ₀ : 0 < κ₀)
    (hκ : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ₀))
    (hκne : ∀ᶠ n in atTop, dpKappa (ε n) (δ n) ≠ 0)
    (hdlim : Tendsto d atTop (𝓝 d₀))
    (hTV : ∀ᶠ n in atTop,
      (probabilityTV (M.localLineLaw h (t n)) M.centerLaw).toReal =
        d n / dpTau n (ε n) (δ n))
    (hS : S ≠ ∞)
    (hsep : Tendsto (fun n =>
      ENNReal.ofReal (dpSigmaSq n (ε n) (δ n)) *
        ENNReal.ofReal (t n ^ 2 * (⟪h, W h⟫ / 8))) atTop (𝓝 S)) :
    S * (1 - ENNReal.ofReal (dpProfilePhi κ₀ d₀)) ≤
      liminf (fun n => ENNReal.ofReal (dpSigmaSq n (ε n) (δ n)) *
        approxDPMinimaxRisk M.modelLaw (fun θ : U => θ.val) n
          (ε n) (δ n) W (T n)) atTop := by
  let θ₀ : U := ⟨M.center, M.center_mem⟩
  let lineMap : ℝ → U := fun s => localParameterLine θ₀ h s
  let Tval : ℕ → Set (E p) := fun n => (fun θ : U => θ.val) '' T n
  have hTline (n : ℕ) :
      {s : ℝ | M.localLinePoint h s ∈ Tval n} =
        {s : ℝ | lineMap s ∈ T n} := by
    ext s
    constructor
    · intro hs
      obtain ⟨θ, hθ, hθval⟩ := hs
      have heq : θ = lineMap s := by
        apply Subtype.ext
        simpa [lineMap, θ₀, CentralL1DensityModel.localLinePoint] using hθval
      change lineMap s ∈ T n
      rw [← heq]
      exact hθ
    · intro hs
      exact ⟨lineMap s, hs, by rfl⟩
  have ha' : ∀ᶠ n in atTop,
      M.localLinePoint h (t n) ∈ Tval n := by
    filter_upwards [ha] with n hn
    exact ⟨lineMap (t n), hn, by rfl⟩
  have hb' : ∀ᶠ n in atTop, M.center ∈ Tval n := by
    filter_upwards [hb] with n hn
    exact ⟨θ₀, hn, by rfl⟩
  have hline := M.approxDPMinimaxRisk_liminf_ge_centralL1_tangent_pair
    h W hW ε δ t d Tval κ₀ d₀ S ht ha' hb' hε hδ hd hκ₀ hκ hκne hdlim
    hTV hS hsep
  have hmono (n : ℕ) :
      approxDPMinimaxRisk (fun s : ℝ => M.localLineLaw h s)
          (fun s : ℝ => M.localLinePoint h s) n (ε n) (δ n) W
          {s | M.localLinePoint h s ∈ Tval n} ≤
        approxDPMinimaxRisk M.modelLaw (fun θ : U => θ.val) n
          (ε n) (δ n) W (T n) := by
    rw [hTline n]
    simpa [lineMap, θ₀, CentralL1DensityModel.localLineLaw,
      CentralL1DensityModel.localLinePoint,
      CentralL1DensityModel.modelLaw] using
      (approxDPMinimaxRisk_precomp_le
        (P := M.modelLaw) (target := fun θ : U => θ.val) lineMap n
          (ε n) (δ n) W (T n))
  have hliminf :
      liminf (fun n => ENNReal.ofReal (dpSigmaSq n (ε n) (δ n)) *
        approxDPMinimaxRisk (fun s : ℝ => M.localLineLaw h s)
          (fun s : ℝ => M.localLinePoint h s) n (ε n) (δ n) W
          {s | M.localLinePoint h s ∈ Tval n}) atTop ≤
      liminf (fun n => ENNReal.ofReal (dpSigmaSq n (ε n) (δ n)) *
        approxDPMinimaxRisk M.modelLaw (fun θ : U => θ.val) n
          (ε n) (δ n) W (T n)) atTop := by
    apply liminf_le_liminf _ (by isBoundedDefault) (by isBoundedDefault)
    filter_upwards [] with n
    exact mul_le_mul_right (hmono n)
      (ENNReal.ofReal (dpSigmaSq n (ε n) (δ n)))
  exact hline.trans hliminf

/- The zero-share endpoint has the same precomposition lift.  Keeping it as a
separate theorem avoids smuggling a positive-share hypothesis into the
`κ = 0` branch and makes the endpoint available on the original parameter
domain. -/
theorem approxDPMinimaxRisk_liminf_ge_centralL1_tangent_pair_full_zero_share
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℕ} {U : Set (E p)}
    (M : CentralL1DensityModel μ U) (h : E p)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (ε δ : ℕ → ℝ) (t d : ℕ → ℝ) (T : ℕ → Set U)
    (d₀ : ℝ) (S : ℝ≥0∞)
    (ht : Tendsto t atTop (𝓝[≠] (0 : ℝ)))
    (ha : ∀ᶠ n in atTop,
      localParameterLine ⟨M.center, M.center_mem⟩ h (t n) ∈ T n)
    (hb : ∀ᶠ n in atTop,
      (⟨M.center, M.center_mem⟩ : U) ∈ T n)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hd : ∀ n, 0 ≤ d n)
    (hκ : ∀ᶠ n in atTop, dpKappa (ε n) (δ n) = 0)
    (hγne : ∀ᶠ n in atTop, dpGamma (ε n) (δ n) ≠ 0)
    (hdlim : Tendsto d atTop (𝓝 d₀))
    (hTV : ∀ᶠ n in atTop,
      (probabilityTV (M.localLineLaw h (t n)) M.centerLaw).toReal =
        d n / dpTau n (ε n) (δ n))
    (hS : S ≠ ∞)
    (hsep : Tendsto (fun n =>
      ENNReal.ofReal (dpSigmaSq n (ε n) (δ n)) *
        ENNReal.ofReal (t n ^ 2 * (⟪h, W h⟫ / 8))) atTop (𝓝 S)) :
    S * (1 - ENNReal.ofReal (dpProfilePhi 0 d₀)) ≤
      liminf (fun n => ENNReal.ofReal (dpSigmaSq n (ε n) (δ n)) *
        approxDPMinimaxRisk M.modelLaw (fun θ : U => θ.val) n
          (ε n) (δ n) W (T n)) atTop := by
  let θ₀ : U := ⟨M.center, M.center_mem⟩
  let lineMap : ℝ → U := fun s => localParameterLine θ₀ h s
  let Tval : ℕ → Set (E p) := fun n => (fun θ : U => θ.val) '' T n
  have hTline (n : ℕ) :
      {s : ℝ | M.localLinePoint h s ∈ Tval n} =
        {s : ℝ | lineMap s ∈ T n} := by
    ext s
    constructor
    · intro hs
      obtain ⟨θ, hθ, hθval⟩ := hs
      have heq : θ = lineMap s := by
        apply Subtype.ext
        simpa [lineMap, θ₀, CentralL1DensityModel.localLinePoint] using hθval
      change lineMap s ∈ T n
      rw [← heq]
      exact hθ
    · intro hs
      exact ⟨lineMap s, hs, by rfl⟩
  have ha' : ∀ᶠ n in atTop,
      M.localLinePoint h (t n) ∈ Tval n := by
    filter_upwards [ha] with n hn
    exact ⟨lineMap (t n), hn, by rfl⟩
  have hb' : ∀ᶠ n in atTop, M.center ∈ Tval n := by
    filter_upwards [hb] with n hn
    exact ⟨θ₀, hn, by rfl⟩
  have hline := M.approxDPMinimaxRisk_liminf_ge_centralL1_tangent_pair_zero_share
    h W hW ε δ t d Tval d₀ S ht ha' hb' hε hδ hd hκ hγne hdlim
    hTV hS hsep
  have hmono (n : ℕ) :
      approxDPMinimaxRisk (fun s : ℝ => M.localLineLaw h s)
          (fun s : ℝ => M.localLinePoint h s) n (ε n) (δ n) W
          {s | M.localLinePoint h s ∈ Tval n} ≤
        approxDPMinimaxRisk M.modelLaw (fun θ : U => θ.val) n
          (ε n) (δ n) W (T n) := by
    rw [hTline n]
    simpa [lineMap, θ₀, CentralL1DensityModel.localLineLaw,
      CentralL1DensityModel.localLinePoint,
      CentralL1DensityModel.modelLaw] using
      (approxDPMinimaxRisk_precomp_le
        (P := M.modelLaw) (target := fun θ : U => θ.val) lineMap n
          (ε n) (δ n) W (T n))
  have hliminf :
      liminf (fun n => ENNReal.ofReal (dpSigmaSq n (ε n) (δ n)) *
        approxDPMinimaxRisk (fun s : ℝ => M.localLineLaw h s)
          (fun s : ℝ => M.localLinePoint h s) n (ε n) (δ n) W
          {s | M.localLinePoint h s ∈ Tval n}) atTop ≤
      liminf (fun n => ENNReal.ofReal (dpSigmaSq n (ε n) (δ n)) *
        approxDPMinimaxRisk M.modelLaw (fun θ : U => θ.val) n
          (ε n) (δ n) W (T n)) atTop := by
    apply liminf_le_liminf _ (by isBoundedDefault) (by isBoundedDefault)
    filter_upwards [] with n
    exact mul_le_mul_right (hmono n)
      (ENNReal.ofReal (dpSigmaSq n (ε n) (δ n)))
  exact hline.trans hliminf

end CentralL1DensityModel

end FormalDP
