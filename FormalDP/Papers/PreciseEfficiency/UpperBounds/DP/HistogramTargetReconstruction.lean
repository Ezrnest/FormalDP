import FormalDP.Papers.PreciseEfficiency.Setup.DPSlowDiagonal
import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.HistogramRiskTransfer
import FormalDP.Analysis.Asymptotics

/-!
# Papers / PreciseEfficiency / UpperBounds / DP / HistogramTargetReconstruction

The last step of the proof of `lem:ambient-kernel-implementation`
is the paragraph *Slow diagonal and
target reconstruction*, following `eq:ambient-uniform-target-expansion`.

## The manuscript's display

Along the slow diagonal `eq:ambient-slow-diagonal` one has, uniformly over the
window `u ∈ R_n K₀`,

  `limsup_n sup_{u ∈ R_n K₀} E_{θ₀ + u/τ_n} ‖Ū_{n,m_n,R_n} − J u‖²_W ≤ 𝔉_{J,W}(K)`,   (1)

where `Ū = Π_R(Z/r_n)` is the clipped, rescaled release and `J = B` is the
derivative of the target `ψ` at `θ₀`.  The uniform target expansion

  `sup_{u ∈ R_n K₀} ‖τ_n (ψ(θ₀ + u/τ_n) − ψ(θ₀)) − J u‖_W → 0`   (2)

then replaces the *normalized* target `J u` by the *true* target.  Setting

  `ψ̂_n = ψ(θ₀) + Ū_{n,m_n,R_n}/τ_n`,

the normalized discrepancy of the estimator against the true parameter is

  `τ_n (ψ̂_n − ψ(θ₀ + u/τ_n)) = Ū − τ_n (ψ(θ₀ + u/τ_n) − ψ(θ₀))`,

so that, writing `c_n(u) = τ_n (ψ(θ₀ + u/τ_n) − ψ(θ₀))` and `a = Ū − J u`,

  `‖τ_n (ψ̂_n − ψ(θ₀ + u/τ_n))‖_W ≤ ‖Ū − J u‖_W + ‖c_n(u) − J u‖_W`,

and the second summand is `≤ gap n` on the window by (2).  Squaring and using
`(a + g)² ≤ (1 + g) a² + (g + g²)` for `g ≥ 0` turns this into

  `E ‖τ_n (ψ̂_n − ψ(θ₀ + u/τ_n))‖²_W ≤ (1 + gap n) E ‖Ū − J u‖²_W + (gap n + gap n²)`,

and `limsup` of the right side is at most `𝔉_{J,W}(K)` because `gap n → 0`.
The normalization by `τ_n²` is exactly the normalization of the risk in the
manuscript: `quadraticLoss W (τ_n • ψ(θ)) (τ_n • ψ̂_n)`
`= τ_n² · quadraticLoss W (ψ(θ)) ψ̂_n`.

## What is proved here

* **Weighted-norm calculus** for a PSD loss operator `W`: `weightedNorm_sq`,
  `weightedNorm_neg`, `weightedNorm_add_le`, `weightedNorm_sub_le`,
  `quadraticLoss_eq_ofReal_weightedNorm_sq` (the `ENNReal` loss is the `ofReal`
  of the square of the weighted norm) and `quadraticLoss_smul_add`
  (`quadraticLoss W (τ • a) (τ • b + D) = quadraticLoss W (τ • (a − b)) D`,
  the algebraic identity that exhibits `ψ̂ = ψ(θ₀) + τ⁻¹ • Ū` in the
  normalized frame).  Also the elementary `(a+g)² ≤ (1+g)a² + (g+g²)`.
* **`lintegral_quadraticLoss_target_le`** — the Minkowski/triangle step in
  integral form: if `‖c − ref‖_W ≤ g` then
  `∫⁻ quadraticLoss W c D ≤ ofReal(1+g) · ∫⁻ quadraticLoss W ref D + ofReal(g+g²)`.
  No measurability of `D` is needed for the inequality, only for splitting the
  constant out of the integral.
* **`limsup_iSup_quadraticLoss_target_le`** — the window-uniform assembly:
  under (2) with an explicit gap sequence `gap → 0` and the hypothesis (1) in
  `ENNReal` form, the same `limsup` bound holds for the true-target loss.
* **`histogramTargetReconstruction_limsup_le`** — the same statement with the
  estimator written out as `ψ̂_n = ψ(θ₀) + τ_n⁻¹ • Ū_n`, i.e. the manuscript's
  last display with `quadraticLoss W (τ_n • ψ(θ)) (τ_n • ψ̂_n)`.
* **`exists_tendsto_zero_gap_of_eventually_le`** and
  **`histogramTargetReconstruction_limsup_le_of_uniform`** — the literal form
  (2) of the expansion (`∀ ε > 0`, eventually on the window) is converted into
  a gap sequence by a diagonal choice, and consumed.
* **`exists_targetWindow_uniformExpansion`** — (2) on a *deterministically
  chosen* slowly expanding window, derived from `HasFDerivAt ψ B θ₀` alone via
  `HasFDerivAt.exists_slowWindow_remainder`.

## Risk bound used as a hypothesis

Bound (1) is an explicit hypothesis, matching the
interface of `UpperBounds/DP/HistogramRiskTransfer.lean` and
`UpperBounds/DP/HistogramProfileTransfer.lean`.  Its proof (profile risk
transfer, exponential moments, slow diagonal) lives in those modules; nothing
here reproves it.


-/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace FormalDP

variable {p m : ℕ}

/-! ## Weighted-norm calculus for a PSD loss operator

`weightedNorm W v = √⟪v, W v⟫` is the loss-weighted seminorm of
`PrivateStatistics/Risk/Minimax.lean`.  The three facts below are what make it
behave like a norm: it is the Hilbert norm of a Gram factor, so it is
subadditive and even.  -/

/-- For PSD `W` the weighted norm is the square root of the quadratic form, so
its square is the quadratic form itself. -/
theorem weightedNorm_sq (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W) (v : E m) :
    weightedNorm W v ^ 2 = ⟪v, W v⟫ := by
  obtain ⟨Q, rfl⟩ := positiveSemidefinite_exists_gram hW
  rw [weightedNorm_gram, gram_inner, real_inner_self_eq_norm_sq]

/-- The weighted norm is even. -/
theorem weightedNorm_neg (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W) (v : E m) :
    weightedNorm W (-v) = weightedNorm W v := by
  obtain ⟨Q, rfl⟩ := positiveSemidefinite_exists_gram hW
  rw [weightedNorm_gram, weightedNorm_gram, map_neg, norm_neg]

/-- The weighted norm is subadditive: triangle inequality in the Gram factor. -/
theorem weightedNorm_add_le (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    (x y : E m) :
    weightedNorm W (x + y) ≤ weightedNorm W x + weightedNorm W y := by
  obtain ⟨Q, rfl⟩ := positiveSemidefinite_exists_gram hW
  rw [weightedNorm_gram, weightedNorm_gram, weightedNorm_gram, map_add]
  exact norm_add_le _ _

/-- The weighted norm of a difference, in the two-sided triangle form. -/
theorem weightedNorm_sub_le (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    (x y : E m) :
    weightedNorm W (x - y) ≤ weightedNorm W x + weightedNorm W y := by
  rw [sub_eq_add_neg]
  exact (weightedNorm_add_le W hW x (-y)).trans
    (add_le_add le_rfl (weightedNorm_neg W hW y).le)

/-- The `ENNReal` quadratic loss of `PrivateStatistics/Risk/Minimax.lean` is the
`ofReal` of the square of the weighted norm. -/
theorem quadraticLoss_eq_ofReal_weightedNorm_sq
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W) (θ z : E m) :
    quadraticLoss W θ z = ENNReal.ofReal (weightedNorm W (z - θ) ^ 2) := by
  rw [quadraticLoss, weightedNorm_sq W hW]

/-- **The normalized frame.**  The estimator `ψ̂ = ψ(θ₀) + τ⁻¹ • Ū` compared
with the target `ψ(θ)` in the `τ`-normalized loss is the loss between `Ū` and
the normalized target `τ • (ψ(θ) − ψ(θ₀))`: the algebraic identity
`τ • ψ(θ) − (τ • ψ(θ₀) + D) = τ • (ψ(θ) − ψ(θ₀)) − D`. -/
theorem quadraticLoss_smul_add (W : E m →L[ℝ] E m) (a b D : E m) (τ : ℝ) :
    quadraticLoss W (τ • a) (τ • b + D) = quadraticLoss W (τ • (a - b)) D := by
  have h : τ • b + D - τ • a = D - τ • (a - b) := by
    rw [smul_sub]
    abel
  rw [quadraticLoss, quadraticLoss, h]

/-- The elementary weighted AM-GM inequality behind the reduction of the
`(‖Ū − Ju‖ + gap)²` bound to a `(1 + gap)` multiple of `‖Ū − Ju‖²`:
`2 a g ≤ g a² + g` for `g ≥ 0`. -/
theorem sq_add_le_one_add_mul_sq_add (a g : ℝ) (hg : 0 ≤ g) :
    (a + g) ^ 2 ≤ (1 + g) * a ^ 2 + (g + g ^ 2) := by
  nlinarith [sq_nonneg (a - 1), mul_nonneg hg (sq_nonneg (a - 1))]

/-! ## The Minkowski step in integral form

For every sample `ω`, the triangle inequality in `‖·‖_W` replaces the
normalized target `ref` by the true normalized target `c` at the cost of the
window gap, and the AM-GM inequality above converts that into a multiplicative
loss of `1 + g` plus an additive `g + g²`.  -/

/-- **Minkowski + AM-GM, integrated.**  If `‖c − ref‖_W ≤ g` with `g ≥ 0`, then
the loss of `D` against `c` is at most `(1 + g)` times the loss of `D` against
`ref`, plus `g + g²`.  This is the single-sample content of the manuscript's
"`Ju` is replaced by the true normalized target uniformly over the window". -/
theorem lintegral_quadraticLoss_target_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : E m →L[ℝ] E m} (hW : PositiveSemidefinite W)
    {D : Ω → E m} (hD : Measurable D) {c ref : E m} {g : ℝ} (hg : 0 ≤ g)
    (hgap : weightedNorm W (c - ref) ≤ g) :
    ∫⁻ ω, quadraticLoss W c (D ω) ∂μ ≤
      ENNReal.ofReal (1 + g) * (∫⁻ ω, quadraticLoss W ref (D ω) ∂μ) +
        ENNReal.ofReal (g + g ^ 2) := by
  have hpt : ∀ ω, quadraticLoss W c (D ω) ≤
      ENNReal.ofReal (1 + g) * quadraticLoss W ref (D ω) + ENNReal.ofReal (g + g ^ 2) := by
    intro ω
    have ha0 : 0 ≤ weightedNorm W (D ω - ref) := weightedNorm_nonneg W _
    have hbc : weightedNorm W (D ω - c) ≤ weightedNorm W (D ω - ref) + g := by
      have hsplit : D ω - c = (D ω - ref) + (ref - c) := by abel
      calc weightedNorm W (D ω - c)
          = weightedNorm W ((D ω - ref) + (ref - c)) := by rw [hsplit]
        _ ≤ weightedNorm W (D ω - ref) + weightedNorm W (ref - c) :=
            weightedNorm_add_le W hW _ _
        _ = weightedNorm W (D ω - ref) + weightedNorm W (c - ref) := by
            rw [show ref - c = -(c - ref) by abel, weightedNorm_neg W hW (c - ref)]
        _ ≤ weightedNorm W (D ω - ref) + g := add_le_add le_rfl hgap
    have hsq : weightedNorm W (D ω - c) ^ 2 ≤
        (1 + g) * weightedNorm W (D ω - ref) ^ 2 + (g + g ^ 2) :=
      ((sq_le_sq₀ (weightedNorm_nonneg W _) (add_nonneg ha0 hg)).mpr hbc).trans
        (sq_add_le_one_add_mul_sq_add _ g hg)
    rw [quadraticLoss_eq_ofReal_weightedNorm_sq W hW c (D ω),
      quadraticLoss_eq_ofReal_weightedNorm_sq W hW ref (D ω)]
    refine (ENNReal.ofReal_le_ofReal hsq).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by linarith : (0 : ℝ) ≤ 1 + g),
      ← ENNReal.ofReal_add (mul_nonneg (by linarith) (sq_nonneg _)) (by positivity)]
  have hF : Measurable (fun ω : Ω => ENNReal.ofReal (1 + g) * quadraticLoss W ref (D ω)) :=
    ((measurable_quadraticLoss W ref).comp hD).const_mul _
  have hconst : (∫⁻ _ : Ω, ENNReal.ofReal (g + g ^ 2) ∂μ) = ENNReal.ofReal (g + g ^ 2) := by
    rw [lintegral_const, measure_univ, mul_one]
  calc ∫⁻ ω, quadraticLoss W c (D ω) ∂μ
      ≤ ∫⁻ ω, (ENNReal.ofReal (1 + g) * quadraticLoss W ref (D ω) +
          ENNReal.ofReal (g + g ^ 2)) ∂μ := lintegral_mono hpt
    _ = (∫⁻ ω, ENNReal.ofReal (1 + g) * quadraticLoss W ref (D ω) ∂μ) +
          (∫⁻ _ : Ω, ENNReal.ofReal (g + g ^ 2) ∂μ) :=
        lintegral_add_left hF _
    _ = ENNReal.ofReal (1 + g) * (∫⁻ ω, quadraticLoss W ref (D ω) ∂μ) +
          ENNReal.ofReal (g + g ^ 2) := by
        rw [lintegral_const_mul' _ _
          (by simp : (ENNReal.ofReal (1 + g) : ℝ≥0∞) ≠ ⊤), hconst]

/-! ## The window-uniform `limsup` assembly

The single-sample step is applied on the window, the sup commutes with the
eventual bound, and `limsup` of `(1 + gap n) · X_n + (gap n + gap n²)` is at
most `limsup X_n` because `gap n → 0`.  The `limsup` arithmetic for `ℝ≥0∞`
uses `ENNReal.limsup_add_of_right_tendsto_zero` and `ENNReal.limsup_mul_le'`,
neither of which requires `CountableInterFilter` — which `atTop` on `ℕ` does not
satisfy.  -/

/-- **The window-uniform transfer of the normalized risk.**  If along the
window `T n` the normalized target `c n u` is uniformly `gap n`-close to the
ideal target `ref n u`, and the ideal normalized risk satisfies (1), then the
true-target normalized risk satisfies the same `limsup` bound. -/
theorem limsup_iSup_quadraticLoss_target_le
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {W : E m →L[ℝ] E m} (hW : PositiveSemidefinite W)
    (μ : ∀ n, E p → Measure (Ω n)) [∀ n, ∀ u, IsProbabilityMeasure (μ n u)]
    (U : ∀ n, Ω n → E m) (hU : ∀ n, Measurable (U n))
    (c ref : ℕ → E p → E m) (T : ℕ → Set (E p))
    (𝔉 : ℝ≥0∞) (gap : ℕ → ℝ)
    (hgap_nn : ∀ n, 0 ≤ gap n) (hgap0 : Tendsto gap atTop (𝓝 0))
    (hwin : ∀ᶠ n in atTop, ∀ u ∈ T n, weightedNorm W (c n u - ref n u) ≤ gap n)
    (href : limsup (fun n => ⨆ u ∈ T n,
      ∫⁻ ω, quadraticLoss W (ref n u) (U n ω) ∂(μ n u)) atTop ≤ 𝔉) :
    limsup (fun n => ⨆ u ∈ T n,
      ∫⁻ ω, quadraticLoss W (c n u) (U n ω) ∂(μ n u)) atTop ≤ 𝔉 := by
  have hpt : ∀ᶠ n in atTop, (⨆ u ∈ T n, ∫⁻ ω, quadraticLoss W (c n u) (U n ω) ∂(μ n u)) ≤
      ENNReal.ofReal (1 + gap n) * (⨆ u ∈ T n,
        ∫⁻ ω, quadraticLoss W (ref n u) (U n ω) ∂(μ n u)) +
        ENNReal.ofReal (gap n + gap n ^ 2) := by
    filter_upwards [hwin] with n hn
    refine iSup_le fun u => iSup_le fun hu => ?_
    refine (lintegral_quadraticLoss_target_le (μ := μ n u) hW (hU n)
      (hgap_nn n) (hn u hu)).trans ?_
    refine add_le_add (mul_le_mul_right ?_ _) le_rfl
    exact le_iSup₂ (f := fun u (_ : u ∈ T n) =>
      ∫⁻ ω, quadraticLoss W (ref n u) (U n ω) ∂(μ n u)) u hu
  have hc : Tendsto (fun n => ENNReal.ofReal (1 + gap n)) atTop (𝓝 1) := by
    have h : Tendsto (fun n => (1 + gap n : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hgap0
    simpa only [Function.comp_def, ENNReal.ofReal_one] using
      (ENNReal.continuous_ofReal.tendsto 1).comp h
  have hd : Tendsto (fun n => ENNReal.ofReal (gap n + gap n ^ 2)) atTop (𝓝 0) := by
    have h : Tendsto (fun n => (gap n + gap n ^ 2 : ℝ)) atTop (𝓝 0) := by
      simpa using hgap0.add (hgap0.pow 2)
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp h
  calc limsup (fun n => ⨆ u ∈ T n,
        ∫⁻ ω, quadraticLoss W (c n u) (U n ω) ∂(μ n u)) atTop
      ≤ limsup (fun n => ENNReal.ofReal (1 + gap n) * (⨆ u ∈ T n,
          ∫⁻ ω, quadraticLoss W (ref n u) (U n ω) ∂(μ n u)) +
          ENNReal.ofReal (gap n + gap n ^ 2)) atTop :=
        limsup_le_limsup hpt (by isBoundedDefault) (by isBoundedDefault)
    _ = limsup (fun n => ENNReal.ofReal (1 + gap n) * (⨆ u ∈ T n,
          ∫⁻ ω, quadraticLoss W (ref n u) (U n ω) ∂(μ n u))) atTop :=
        ENNReal.limsup_add_of_right_tendsto_zero hd _
    _ ≤ limsup (fun n => ENNReal.ofReal (1 + gap n)) atTop *
          limsup (fun n => ⨆ u ∈ T n,
            ∫⁻ ω, quadraticLoss W (ref n u) (U n ω) ∂(μ n u)) atTop :=
        ENNReal.limsup_mul_le'
          (Or.inl (by rw [hc.limsup_eq]; exact one_ne_zero))
          (Or.inl (by rw [hc.limsup_eq]; exact ENNReal.one_ne_top))
    _ = limsup (fun n => ⨆ u ∈ T n,
          ∫⁻ ω, quadraticLoss W (ref n u) (U n ω) ∂(μ n u)) atTop := by
        rw [hc.limsup_eq, one_mul]
    _ ≤ 𝔉 := href

/-! ## The manuscript's last display

The estimator is `ψ̂_n = ψ(θ₀) + τ_n⁻¹ • Ū_n`, and the normalized risk of `ψ̂_n`
at `θ = θ₀ + τ_n⁻¹ • u` is
`quadraticLoss W (τ_n • ψ(θ)) (τ_n • ψ̂_n) = τ_n² · quadraticLoss W (ψ(θ)) ψ̂_n`,
which is the quantity bounded by `𝔉_{J,W}(K)` in the manuscript.  -/

/-- **The manuscript's final step.**  With `ψ̂_n = ψ(θ₀) + τ_n⁻¹ • Ū_n`, the
window-uniform normalized risk of the actual estimator is bounded by the same
`limsup` constant as the normalized risk against the ideal target `J u = B u`:
hypothesis (1) for `Ū` against `J u`, and the uniform target expansion (2) on
the window `T n`, give

  `limsup_n sup_{u ∈ T n} E_θ quadraticLoss W (τ_n • ψ(θ)) (τ_n • ψ̂_n) ≤ 𝔉`,

with `θ = θ₀ + τ_n⁻¹ • u`. -/
theorem histogramTargetReconstruction_limsup_le
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {W : E m →L[ℝ] E m} (hW : PositiveSemidefinite W)
    (μ : ∀ n, E p → Measure (Ω n)) [∀ n, ∀ u, IsProbabilityMeasure (μ n u)]
    (Ū : ∀ n, Ω n → E m) (hŪ : ∀ n, Measurable (Ū n))
    (θ₀ : E p) (ψ : E p → E m) (B : E p →L[ℝ] E m)
    (τ : ℕ → ℝ) (T : ℕ → Set (E p)) (𝔉 : ℝ≥0∞) (gap : ℕ → ℝ)
    (hgap_nn : ∀ n, 0 ≤ gap n) (hgap0 : Tendsto gap atTop (𝓝 0))
    (htarget : ∀ᶠ n in atTop, ∀ u ∈ T n,
      weightedNorm W (τ n • (ψ (θ₀ + (τ n)⁻¹ • u) - ψ θ₀) - B u) ≤ gap n)
    (href : limsup (fun n => ⨆ u ∈ T n,
      ∫⁻ ω, quadraticLoss W (B u) (Ū n ω) ∂(μ n u)) atTop ≤ 𝔉) :
    limsup (fun n => ⨆ u ∈ T n,
      ∫⁻ ω, quadraticLoss W (τ n • ψ (θ₀ + (τ n)⁻¹ • u))
        (τ n • ψ θ₀ + Ū n ω) ∂(μ n u)) atTop ≤ 𝔉 :=
  by
  simpa only [quadraticLoss_smul_add] using
    limsup_iSup_quadraticLoss_target_le (Ω := Ω) hW μ Ū hŪ
      (fun n u => τ n • (ψ (θ₀ + (τ n)⁻¹ • u) - ψ θ₀)) (fun _ u => B u) T 𝔉 gap
      hgap_nn hgap0 htarget href

/-! ## Consuming the expansion in its literal `∀ ε > 0` form

`eq:ambient-uniform-target-expansion` is the statement that the window-uniform
sup of the normalized target remainder vanishes.  Its `∀ ε > 0, eventually`
form is turned into a gap sequence by a diagonal choice, using
`exists_eventual_diagonal`: on a subsequence the bound holds with
`ε = 1/(k + 1)`, and `k → ∞` along the diagonal.  -/

/-- **A gap sequence out of a vanishing uniform error.**  If the window-uniform
error is eventually below every `1/(k+1)`, then there is a single sequence
`gap → 0` that dominates it eventually on the whole window. -/
theorem exists_tendsto_zero_gap_of_eventually_le
    {W : E m →L[ℝ] E m} (D : ℕ → E p → E m) (T : ℕ → Set (E p))
    (h : ∀ k : ℕ, ∀ᶠ n in atTop, ∀ u ∈ T n,
      weightedNorm W (D n u) ≤ 1 / ((k : ℝ) + 1)) :
    ∃ gap : ℕ → ℝ, (∀ n, 0 ≤ gap n) ∧ Tendsto gap atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ u ∈ T n, weightedNorm W (D n u) ≤ gap n := by
  obtain ⟨k, hk, hQ⟩ := exists_eventual_diagonal
    (fun j n => ∀ u ∈ T n, weightedNorm W (D n u) ≤ 1 / ((j : ℝ) + 1)) h
  refine ⟨fun n => 1 / ((k n : ℝ) + 1), fun n => by positivity, ?_, hQ⟩
  have hkR : Tendsto (fun n => (k n : ℝ) + 1) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hk).atTop_add tendsto_const_nhds
  simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hkR

/-- **The manuscript's final step, with the target expansion in its literal
form.**  This is `histogramTargetReconstruction_limsup_le` with the gap
sequence replaced by the hypothesis that, for every `ε > 0`, the normalized
target remainder is eventually below `ε` uniformly on the window. -/
theorem histogramTargetReconstruction_limsup_le_of_uniform
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {W : E m →L[ℝ] E m} (hW : PositiveSemidefinite W)
    (μ : ∀ n, E p → Measure (Ω n)) [∀ n, ∀ u, IsProbabilityMeasure (μ n u)]
    (Ū : ∀ n, Ω n → E m) (hŪ : ∀ n, Measurable (Ū n))
    (θ₀ : E p) (ψ : E p → E m) (B : E p →L[ℝ] E m)
    (τ : ℕ → ℝ) (T : ℕ → Set (E p)) (𝔉 : ℝ≥0∞)
    (htarget : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u ∈ T n,
      weightedNorm W (τ n • (ψ (θ₀ + (τ n)⁻¹ • u) - ψ θ₀) - B u) ≤ ε)
    (href : limsup (fun n => ⨆ u ∈ T n,
      ∫⁻ ω, quadraticLoss W (B u) (Ū n ω) ∂(μ n u)) atTop ≤ 𝔉) :
    limsup (fun n => ⨆ u ∈ T n,
      ∫⁻ ω, quadraticLoss W (τ n • ψ (θ₀ + (τ n)⁻¹ • u))
        (τ n • ψ θ₀ + Ū n ω) ∂(μ n u)) atTop ≤ 𝔉 := by
  obtain ⟨gap, hgap_nn, hgap0, hgap_win⟩ :=
    exists_tendsto_zero_gap_of_eventually_le
      (fun n u => τ n • (ψ (θ₀ + (τ n)⁻¹ • u) - ψ θ₀) - B u) T
      (fun k => htarget (1 / ((k : ℝ) + 1)) (by positivity))
  exact histogramTargetReconstruction_limsup_le (Ω := Ω) hW μ Ū hŪ θ₀ ψ B τ T 𝔉
    gap hgap_nn hgap0 hgap_win href

/-! ## The expansion from differentiability alone

`eq:ambient-uniform-target-expansion` is not an extra hypothesis in the
manuscript: it follows from differentiability of `ψ` at `θ₀` on a
*deterministically chosen* slowly expanding window, together with
`τ_n → ∞` (`σ_n = τ_n⁻¹ → 0`).  The window and the expansion are produced here
by `HasFDerivAt.exists_slowWindow_remainder` (`FormalDP/Analysis/Asymptotics.lean`),
weighted by `W` and normalized by `τ_n`, so that the caller only has to supply
the derivative `B` and the calibration `τ_n → ∞`.  -/

/-- **The uniform target expansion on a slow window, from differentiability.**
If `ψ` has derivative `B` at `θ₀` and `σ → 0`, there is a radius sequence
`R → ∞` with `R_n σ_n → 0` such that, on `‖u‖ ≤ R_n`,

  `‖ψ(θ₀ + σ_n u) − ψ(θ₀) − σ_n • B u‖ ≤ ε σ_n` eventually, for every `ε > 0`.

Rewritten in the manuscript's normalization (`σ = τ⁻¹`) and weighted by `W`,
this is exactly `eq:ambient-uniform-target-expansion`:
`sup_{u ∈ T_n} ‖τ_n(ψ(θ₀ + u/τ_n) − ψ(θ₀)) − B u‖_W → 0`. -/
theorem exists_targetWindow_uniformExpansion
    {W : E m →L[ℝ] E m} {θ₀ : E p} {ψ : E p → E m} {B : E p →L[ℝ] E m}
    (hd : HasFDerivAt ψ B θ₀)
    (σ : ℕ → ℝ) (hσpos : ∀ n, 0 < σ n) (hσ0 : Tendsto σ atTop (𝓝 0)) :
    ∃ R : ℕ → ℝ≥0, Tendsto (fun n => (R n : ℝ)) atTop atTop ∧
      Tendsto (fun n => (R n : ℝ) * σ n) atTop (𝓝 0) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u : E p, ‖u‖ ≤ (R n : ℝ) →
        weightedNorm W ((σ n)⁻¹ • (ψ (θ₀ + σ n • u) - ψ θ₀) - B u) ≤ ε := by
  obtain ⟨R, hR, hRσ, hrem⟩ :=
    HasFDerivAt.exists_slowWindow_remainder hd σ (fun n => (hσpos n).le) hσ0
  refine ⟨R, hR, hRσ, fun ε hε => ?_⟩
  have hc : 0 < Real.sqrt ‖W‖ + 1 := by positivity
  filter_upwards [hrem (ε / (Real.sqrt ‖W‖ + 1)) (div_pos hε hc)] with n hn
  intro u hu
  have hσn := hσpos n
  have hsplit : (σ n)⁻¹ • (ψ (θ₀ + σ n • u) - ψ θ₀) - B u =
      (σ n)⁻¹ • (ψ (θ₀ + σ n • u) - ψ θ₀ - σ n • B u) := by
    simp only [smul_sub, smul_smul, inv_mul_cancel₀ hσn.ne', one_smul]
  rw [hsplit]
  calc weightedNorm W ((σ n)⁻¹ • (ψ (θ₀ + σ n • u) - ψ θ₀ - σ n • B u))
      ≤ Real.sqrt ‖W‖ * ‖(σ n)⁻¹ • (ψ (θ₀ + σ n • u) - ψ θ₀ - σ n • B u)‖ :=
        weightedNorm_le_opNorm W _
    _ = Real.sqrt ‖W‖ * ((σ n)⁻¹ * ‖ψ (θ₀ + σ n • u) - ψ θ₀ - σ n • B u‖) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hσn)]
    _ ≤ Real.sqrt ‖W‖ * ((σ n)⁻¹ * ((ε / (Real.sqrt ‖W‖ + 1)) * σ n)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hn u hu) (inv_nonneg.mpr hσn.le))
          (Real.sqrt_nonneg ‖W‖)
    _ = Real.sqrt ‖W‖ * (ε / (Real.sqrt ‖W‖ + 1)) := by
        have hinner : (σ n)⁻¹ * ((ε / (Real.sqrt ‖W‖ + 1)) * σ n) =
            ε / (Real.sqrt ‖W‖ + 1) := by
          rw [mul_comm (ε / (Real.sqrt ‖W‖ + 1)) (σ n), ← mul_assoc,
            inv_mul_cancel₀ hσn.ne', one_mul]
        rw [hinner]
    _ ≤ ε := by
        rw [← mul_div_assoc]
        exact (div_le_iff₀ hc).mpr (by nlinarith [Real.sqrt_nonneg ‖W‖, hε.le])

/-- **The manuscript's final step in its self-contained form.**  The target
expansion is not assumed: it is produced from `HasFDerivAt ψ B θ₀` by
`exists_targetWindow_uniformExpansion` on a deterministically chosen slowly
expanding window `R_n → ∞` with `R_n / τ_n → 0`.  The caller supplies the
derivative, the calibration `τ_n > 0`, `τ_n⁻¹ → 0`, and the
normalized risk bound (1) on the windows generated by that choice — phrased,
as a diagonal choice of `R` must, for every `R` that is slowly expanding
(`R_n → ∞` and `R_n / τ_n → 0`) — and obtains the existence of a window on
which the actual estimator `ψ̂_n = ψ(θ₀) + τ_n⁻¹ • Ū_n` attains the same
`limsup` constant as the ideal target. -/
theorem histogramTargetReconstruction_limsup_le_of_differentiable
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {W : E m →L[ℝ] E m} (hW : PositiveSemidefinite W)
    (μ : ∀ n, E p → Measure (Ω n)) [∀ n, ∀ u, IsProbabilityMeasure (μ n u)]
    (Ū : ∀ n, Ω n → E m) (hŪ : ∀ n, Measurable (Ū n))
    (θ₀ : E p) (ψ : E p → E m) (B : E p →L[ℝ] E m)
    (hd : HasFDerivAt ψ B θ₀)
    (τ : ℕ → ℝ) (hτpos : ∀ n, 0 < τ n)
    (hτinv : Tendsto (fun n => (τ n)⁻¹) atTop (𝓝 0)) (𝔉 : ℝ≥0∞)
    (href : ∀ R : ℕ → ℝ≥0, Tendsto (fun n => (R n : ℝ)) atTop atTop →
        Tendsto (fun n => (R n : ℝ) * (τ n)⁻¹) atTop (𝓝 0) →
        limsup (fun n => ⨆ u ∈ {u : E p | ‖u‖ ≤ (R n : ℝ)},
          ∫⁻ ω, quadraticLoss W (B u) (Ū n ω) ∂(μ n u)) atTop ≤ 𝔉) :
    ∃ R : ℕ → ℝ≥0, Tendsto (fun n => (R n : ℝ)) atTop atTop ∧
      Tendsto (fun n => (R n : ℝ) * (τ n)⁻¹) atTop (𝓝 0) ∧
      limsup (fun n => ⨆ u ∈ {u : E p | ‖u‖ ≤ (R n : ℝ)},
        ∫⁻ ω, quadraticLoss W (τ n • ψ (θ₀ + (τ n)⁻¹ • u))
          (τ n • ψ θ₀ + Ū n ω) ∂(μ n u)) atTop ≤ 𝔉 := by
  obtain ⟨R, hR, hRσ, hexp⟩ := exists_targetWindow_uniformExpansion (W := W) hd
    (fun n => (τ n)⁻¹) (fun n => inv_pos.mpr (hτpos n)) hτinv
  refine ⟨R, hR, hRσ, ?_⟩
  refine histogramTargetReconstruction_limsup_le_of_uniform (Ω := Ω) hW μ Ū hŪ θ₀ ψ B τ
    (fun n => {u : E p | ‖u‖ ≤ (R n : ℝ)}) 𝔉 (fun ε hε => ?_) (href R hR hRσ)
  filter_upwards [hexp ε hε] with n hn
  intro u hu
  simpa only [inv_inv] using hn u hu

/-- The same slow histogram radius controls the normalized nonlinear target.
The choices depend on approximation errors, dimensions, scales and the target,
and contain no profile kernel or supplied target-error certificate. -/
theorem exists_histogram_target_diagonal
    {p ℓ : ℕ} {ψ : E p → E ℓ} {θ₀ : E p} {J : E p →L[ℝ] E ℓ}
    (hψ : HasFDerivAt ψ J θ₀) (W : E ℓ →L[ℝ] E ℓ)
    (a : ℕ → ℝ) (ha : Tendsto a atTop (𝓝 0)) (d : ℕ → ℕ)
    (τ : ℕ → ℝ) (hτ : Tendsto τ atTop atTop)
    (γ : ℕ → ℝ) (hγ : Tendsto (fun n : ℕ => (n : ℝ) * γ n ^ 2) atTop (𝓝 0))
    (ω : ℝ → ℝ) (hω : Tendsto ω (𝓝 0) (𝓝 0))
    (hωnn : ∀ u, 0 ≤ ω u) {C₀ ρ : ℝ} (hC₀ : 0 ≤ C₀) (hρ : 0 < ρ) :
    ∃ (R : ℕ → ℝ) (m : ℕ → ℕ), (∀ n, 0 ≤ R n) ∧
      Tendsto R atTop atTop ∧ Tendsto m atTop atTop ∧
      Tendsto (fun n => R n / τ n) atTop (𝓝 0) ∧
      Tendsto (fun n => R n ^ 3 * a (m n)) atTop (𝓝 0) ∧
      Tendsto (fun n => R n ^ 3 * ω (C₀ * R n / τ n)) atTop (𝓝 0) ∧
      Tendsto (fun n => R n ^ 2 * Real.sqrt ((d (m n) : ℝ) * ((n : ℝ) * γ n ^ 2)))
        atTop (𝓝 0) ∧
      Tendsto (fun n => R n ^ 2 * ((n : ℝ) * γ n ^ 2)) atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, C₀ * R n / τ n ≤ ρ) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u : E p, ‖u‖ ≤ C₀ * R n →
        weightedNorm W (τ n • (ψ (θ₀ + (τ n)⁻¹ • u) - ψ θ₀) - J u) ≤ ε := by
  let σ : ℕ → ℝ := fun n => (max 1 (τ n))⁻¹
  have hσpos : ∀ n, 0 < σ n := fun n => inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have hσeq : σ =ᶠ[atTop] (fun n => (τ n)⁻¹) := by
    filter_upwards [hτ.eventually_ge_atTop 1] with n hn
    simp only [σ, max_eq_right hn]
  have hσlim : Tendsto σ atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp hτ).congr' hσeq.symm
  let condition : ℝ → ℕ → Prop := fun R n => C₀ * R / τ n ≤ ρ ∧
    ∀ u : E p, ‖u‖ ≤ C₀ * R →
      weightedNorm W (τ n • (ψ (θ₀ + (τ n)⁻¹ • u) - ψ θ₀) - J u) ≤ 1 / (R + 1)
  have hc : ∀ j : ℕ, ∀ᶠ n in atTop, condition (j : ℝ) n := by
    intro j
    have hp : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    have hr : Tendsto (fun n => C₀ * (j : ℝ) / τ n) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
        (tendsto_inv_atTop_zero.comp hτ).const_mul (C₀ * (j : ℝ))
    obtain ⟨e, henn, helim, he⟩ := HasFDerivAt.exists_fixedRadius_normalized_error hψ σ
      (fun n => (hσpos n).le) (Filter.Eventually.of_forall hσpos) hσlim
      (mul_nonneg hC₀ (Nat.cast_nonneg j))
    have hwelim : Tendsto (fun n => Real.sqrt ‖W‖ * e n) atTop (𝓝 0) := by
      simpa using helim.const_mul (Real.sqrt ‖W‖)
    filter_upwards [hr.eventually (gt_mem_nhds hρ), he, hσeq,
      hwelim.eventually (gt_mem_nhds hp)] with n hn heq hs hnw
    refine ⟨hn.le, ?_⟩
    intro u hu
    have hnorm := heq u hu
    rw [hs, inv_inv] at hnorm
    exact ((weightedNorm_le_opNorm W _).trans
      (mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg _))).trans hnw.le
  have hω0 : ω 0 = 0 := by
    have h : Tendsto (fun _ : ℕ => ω 0) atTop (𝓝 0) := hω.comp tendsto_const_nhds
    exact tendsto_nhds_unique tendsto_const_nhds h
  obtain ⟨R, m, hRnn, hcR, hR, hm, hRτ, hRa, hRω, hRd, hRγ⟩ :=
    exists_slowRadius_index_diagonal_with_conditions a ha d τ hτ γ hγ ω
      (hω.mono_left nhdsWithin_le_nhds) hω0 hωnn hC₀ condition hc
  refine ⟨R, m, hRnn, hR, hm, hRτ, hRa, hRω, hRd, hRγ,
    hcR.mono (fun n hn => hn.1), ?_⟩
  have hgap : Tendsto (fun n => 1 / (R n + 1)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using
      tendsto_inv_atTop_zero.comp (hR.atTop_add tendsto_const_nhds)
  intro ε hε
  filter_upwards [hcR, hgap.eventually (gt_mem_nhds hε)] with n hn he
  intro u hu
  exact (hn.2 u hu).trans he.le

end FormalDP
