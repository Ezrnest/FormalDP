import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.HistogramAttainmentAssembly
import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.HistogramTargetReconstruction
import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.HistogramEstimatorPrivacy

/-!
# Papers / PreciseEfficiency / UpperBounds / DP / HistogramFinalAttainment

The last two steps of `lem:ambient-kernel-implementation`
and the assembly of
`thm:privacy-regime-attainment`.

## The `href` slot of the target reconstruction

`UpperBounds/DP/HistogramAttainmentAssembly.lean` lands the manuscript's display

  `limsup_n sup_{h ∈ K₀} E ‖Π_{Λ_J R_n}(Z/r_n) − J h‖²_W ≤ 𝔉_{J,W}(K)`,      (1)

where the sup is over the *fixed* readout window `K₀` and the growing clip
radius `Λ_J R_n = readoutRadius J W K₀ * R n` is the manuscript's `𝓑_R`.  In
`UpperBounds/DP/HistogramTargetReconstruction.lean` the last step of the lemma
consumes, as an explicit hypothesis `href`, the same display rewritten as a
risk of a *release*,

  `limsup_n sup_{u ∈ T n} ∫⁻ ω, quadraticLoss W (B u) (Ū n ω) ∂(μ n u) ≤ 𝔉`.

The bridge between the two is `profileRisk_eq_bind`
(`PrivateStatistics/ProfileRisk.lean`): the profile risk of the pushed-forward
query law `(P n u).map (H n u)` is the lintegral of the loss against the
joint law `((P n u).map (H n u)).bind K.kernel`.  With

  `μ n u := ((P n u).map (H n u)).bind K.kernel`,
  `Ū n ω := Π_{Λ_J R_n}((r n)⁻¹ • ω)`,
  `loss_u z := quadraticLoss W (J u) (Π_{Λ_J R_n}((r n)⁻¹ • z))`

the two displays are the *same* statement, and `href_of_profileRisk_window`
below is that rewriting.  No hypothesis of the assembly is reproved.

## The window: fixed `K₀` versus the growing `R_n K₀`

The manuscript's sup is over the *growing* window `R_n K₀`
(`sup_{u ∈ R_n K₀}`, `eq:ambient-uniform-target-expansion` and the display
following it), and the transfer inequality `eq:ambient-profile-risk-transfer` is
quoted there for `h` with `q₀(h) ≤ R`, i.e. for `h` in the readout ball of
radius `R_n`. The risk bound here is a
bound on the *fixed* window `K₀` with the clip radius `Λ_J R_n`. The transfer
is applied at the unit parameter `h ∈ K₀`, so `𝓑_{R_n}` is padded by `Λ_J ≥ 1`
and the window does not grow with `n`.

The growing window is recovered here in
`windowRisk_limsup_le_of_slowDiagonal_tangentL1`: it is the *same* per-`n`
transfer inequality (`profileRisk_ambient_projection_transfer` with
`Λ := readoutRadius J W K₀`, `R := R n`) followed by the *same* two-term
`limsup` collapse (`tendsto_twoTermRiskBound`) as in the assembly, but the sup
at stage `n` is taken over an arbitrary window `T n`, the only new input being
the ball-membership hypothesis

  `hwin : ∀ n u, u ∈ T n → ‖J u‖_W ≤ readoutRadius J W K₀ * R n`,

which is exactly the manuscript's `q₀(u) ≤ Λ_J R_n` (for `J` linear and
`T n = {u | ‖u‖ ≤ R n}` it follows from a Lipschitz bound, see
`windowRisk_limsup_le_of_euclideanWindow`).  `href_of_profileRisk_window` then
turns the conclusion into the `href` slot, and
`histogramTargetReconstruction_limsup_le_of_uniform` converts the normalized
target into the true one, giving the manuscript's last display for the actual
estimator `ψ̂_n = ψ(θ₀) + Ū_{n,m_n,R_n}/τ_n`,

  `limsup_n sup_{u ∈ T n} E quadraticLoss W (τ_n ψ(θ₀ + u/τ_n)) (τ_n ψ̂_n)
      ≤ 𝔉_{J,W}(K)`.

## The last step of `thm:privacy-regime-attainment`

The final theorem is

  `∀ ξ > 0, ∃ K, 𝔉_{J,W}(K) ≤ ⨅ K, 𝔉_{J,W}(K) + ξ ∧ (the limsup bound)`,

with `⨅ K, 𝔉_{J,W}(K) = ambientProfileConstant κ A J W` — the library's
`inf_K sup_h` over the *whole* parameter space (`PrivateStatistics/Risk/
AmbientProfileConstant.lean`), i.e. literally the manuscript's `𝔠(W)`.  The
kernel is chosen from the definition of the infimum; the degenerate case
`𝔠(W) = ⊤` is excluded by the hypothesis `𝔠(W) < ⊤`, which is the manuscript's
`𝔠(W) < ∞`.  The order `sup_u` inside `limsup_n` is never swapped, and `ξ`
stays outermost with `K` depending on it.


-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace FormalDP

variable {p d : ℕ}

/-! ## The `href` slot -/

/-- Measurability of the clipped readout loss: three measurable stages,
`z ↦ (r n)⁻¹ • z`, the radial clip, and `quadraticLoss W (J u)`. -/
theorem measurable_quadraticLoss_readoutClip (W : E d →L[ℝ] E d) (J : E p → E d)
    (u : E p) (r ρ : ℝ) :
    Measurable (fun z : E d => quadraticLoss W (J u)
      (weightedRadialClip W 0 ρ (r⁻¹ • z))) :=
  (measurable_quadraticLoss W (J u)).comp
    ((weightedRadialClip_measurable W 0 ρ).comp (measurable_const.fun_smul measurable_id))

/-- **The `href` slot of `histogramTargetReconstruction_limsup_le`.**  A
`limsup` bound on the window-uniform profile risks of the pushed-forward query
laws is the `href` hypothesis of the target reconstruction: both are the same
integral, by `profileRisk_eq_bind`, of the readout-clipped loss against the
joint law of query and release. -/
theorem href_of_profileRisk_window
    {κ : ℝ} {V Ω : Type*} [MeasurableSpace V] [PseudoMetricSpace V]
    [MeasurableSpace Ω]
    (K : ProfileKernel κ V (E d)) (P : ℕ → E p → Measure Ω) (H : ℕ → E p → Ω → V)
    (J : E p → E d) (W : E d →L[ℝ] E d) {K₀ : Set (E p)}
    (r R : ℕ → ℝ) (T : ℕ → Set (E p)) (𝔉 : ℝ≥0∞)
    (hpr : limsup (fun n => ⨆ u ∈ T n, profileRisk K ((P n u).map (H n u))
      (fun z : E d => quadraticLoss W (J u)
        (weightedRadialClip W 0 (readoutRadius J W K₀ * R n) ((r n)⁻¹ • z)))) atTop ≤ 𝔉) :
    limsup (fun n => ⨆ u ∈ T n, ∫⁻ ω : E d, quadraticLoss W (J u)
      (weightedRadialClip W 0 (readoutRadius J W K₀ * R n) ((r n)⁻¹ • ω))
      ∂(((P n u).map (H n u)).bind K.kernel)) atTop ≤ 𝔉 := by
  have hcongr : (fun n => ⨆ u ∈ T n, ∫⁻ ω : E d, quadraticLoss W (J u)
      (weightedRadialClip W 0 (readoutRadius J W K₀ * R n) ((r n)⁻¹ • ω))
      ∂(((P n u).map (H n u)).bind K.kernel)) =
      (fun n => ⨆ u ∈ T n, profileRisk K ((P n u).map (H n u))
        (fun z : E d => quadraticLoss W (J u)
          (weightedRadialClip W 0 (readoutRadius J W K₀ * R n) ((r n)⁻¹ • z)))) := by
    funext n
    refine iSup_congr fun u => iSup_congr fun _ => ?_
    exact (profileRisk_eq_bind K ((P n u).map (H n u)) _
      (measurable_quadraticLoss_readoutClip W J u (r n)
        (readoutRadius J W K₀ * R n))).symm
  rw [hcongr]
  exact hpr

/-! ## The final bound in the manuscript

`limsup_profileRisk_le_of_slowDiagonal_tangentL1` supplies (1) on the fixed
window `K₀`; the `href` slot above turns it into the risk of the release, and
`histogramTargetReconstruction_limsup_le` replaces the normalized target `J u`
by the true target.  The estimator is `ψ̂_n = ψ(θ₀) + Ū_{n,m_n,R_n}/τ_n` with
`Ū_{n,m_n,R_n} = Π_{Λ_J R_n}(Z/r_n)`. -/

theorem estimatorRisk_limsup_le_of_slowDiagonal_tangentL1
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {μ : Measure X}
    (K : ProfileKernel κ (TangentL1 μ) (E d))
    (s : X → E p) (J : E p →L[ℝ] E d) (W : E d →L[ℝ] E d) (hW : PositiveSemidefinite W)
    {K₀ : Set (E p)}
    (hbdd : BddAbove ((fun h : E p => weightedNorm W (J h)) '' K₀))
    (hK₀ : K₀.Nonempty)
    (P : ℕ → E p → Measure Ω) [∀ n h, IsProbabilityMeasure (P n h)]
    (G : ℕ → E p → Ω → X → ℝ)
    (hGint : ∀ n h ω, Integrable (G n h ω) μ)
    (hGm : ∀ n h ω, ∫ x, G n h ω x ∂μ = 0)
    (hGmeas : ∀ n h, Measurable fun ω =>
      halfTangentCoordinate (G n h ω) (hGint n h ω) (hGm n h ω))
    (hSint : ∀ h, Integrable (ambientScoreDirection s h) μ)
    (hSm : ∀ h, ∫ x, ambientScoreDirection s h x ∂μ = 0)
    (r R x c : ℕ → ℝ) (hrpos : ∀ n, 0 < r n) (hr : Tendsto r atTop (𝓝 1))
    (hR : ∀ n, 1 ≤ R n)
    (hx : Tendsto x atTop (𝓝 0))
    (hF : ∀ n h, ∫⁻ ω, profileFactor κ
        (r n * ambientNorm μ (fun y => G n h ω y - ambientScoreDirection s h y)) ∂(P n h)
      ≤ ENNReal.ofReal (Real.exp (x n)))
    (hΔ : ∀ n h, ∫⁻ ω, profileDefect κ
        (r n * ambientNorm μ (fun y => G n h ω y - ambientScoreDirection s h y)) ∂(P n h)
      ≤ ENNReal.ofReal (c n))
    (hRc : Tendsto (fun n => R n ^ 2 * c n) atTop (𝓝 0))
    (τ : ℕ → ℝ) (θ₀ : E p) (ψ : E p → E d)
    (gap : ℕ → ℝ) (hgap_nn : ∀ n, 0 ≤ gap n) (hgap0 : Tendsto gap atTop (𝓝 0))
    (htarget : ∀ᶠ n in atTop, ∀ u ∈ K₀,
      weightedNorm W (τ n • (ψ (θ₀ + (τ n)⁻¹ • u) - ψ θ₀) - J u) ≤ gap n) :
    limsup (fun n => ⨆ u ∈ K₀, ∫⁻ ω : E d,
      quadraticLoss W (τ n • ψ (θ₀ + (τ n)⁻¹ • u))
        (τ n • ψ θ₀ +
          weightedRadialClip W 0 (readoutRadius J W K₀ * R n) ((r n)⁻¹ • ω))
      ∂(((P n u).map (fun ω => r n •
          halfTangentCoordinate (G n u ω) (hGint n u ω) (hGm n u ω))).bind K.kernel)) atTop
      ≤ ambientScoreSliceRisk K
          (fun h => halfTangentCoordinate (ambientScoreDirection s h) (hSint h) (hSm h))
          (fun h => J h) W := by
  have hH : ∀ n u, Measurable (fun ω => r n •
      halfTangentCoordinate (G n u ω) (hGint n u ω) (hGm n u ω)) :=
    fun n u => (hGmeas n u).const_smul (r n)
  have hasm := limsup_profileRisk_le_of_slowDiagonal_tangentL1 hκ hκ1 K s (fun h => J h) W hW
    hbdd hK₀ P G hGint hGm hGmeas hSint hSm r R x c hrpos hr hR
    (fun n h => map_smul J (r n) h) hx hF hΔ hRc
  have hpr : limsup (fun n => ⨆ u ∈ K₀, ∫⁻ ω : E d, quadraticLoss W (J u)
      (weightedRadialClip W 0 (readoutRadius J W K₀ * R n) ((r n)⁻¹ • ω))
      ∂(((P n u).map (fun ω => r n •
          halfTangentCoordinate (G n u ω) (hGint n u ω) (hGm n u ω))).bind K.kernel)) atTop
      ≤ ambientScoreSliceRisk K
          (fun h => halfTangentCoordinate (ambientScoreDirection s h) (hSint h) (hSm h))
          (fun h => J h) W :=
    href_of_profileRisk_window (K := K) (P := P)
      (H := fun n u ω => r n • halfTangentCoordinate (G n u ω) (hGint n u ω) (hGm n u ω))
      (J := fun h => J h) (W := W) (K₀ := K₀) r R (fun _ => K₀) _ hasm
  haveI : ∀ n u, IsProbabilityMeasure
      ((((P n u).map (fun ω => r n •
          halfTangentCoordinate (G n u ω) (hGint n u ω) (hGm n u ω)))).bind K.kernel) :=
    fun n u => by
      haveI hmap : IsProbabilityMeasure ((P n u).map (fun ω => r n •
          halfTangentCoordinate (G n u ω) (hGint n u ω) (hGm n u ω))) :=
        ⟨by rw [Measure.map_apply (hH n u) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
      infer_instance
  exact histogramTargetReconstruction_limsup_le (Ω := fun _ : ℕ => E d) hW
    (fun n u => (((P n u).map (fun ω => r n •
      halfTangentCoordinate (G n u ω) (hGint n u ω) (hGm n u ω)))).bind K.kernel)
    (fun n ω => weightedRadialClip W 0 (readoutRadius J W K₀ * R n) ((r n)⁻¹ • ω))
    (fun n => (weightedRadialClip_measurable W 0 _).comp
      (measurable_const.fun_smul measurable_id))
    θ₀ ψ J τ (fun _ => K₀) _ gap hgap_nn hgap0 htarget hpr

/-! ## The growing window `R_n K₀`

The manuscript's sup at stage `n` is over `R_n K₀`, i.e. over the readout ball
of radius `Λ_J R_n`.  The transfer inequality is applied here at the *dilated*
parameter, with `Λ := readoutRadius J W K₀` and `R := R n` and the only extra
input being the ball membership `hwin`; the rest of the argument is the
assembly's. -/

/-- Growing-window transfer for varying observation spaces, including Dataset X n.
Positivity and error bounds are required only eventually, and only at parameters
inside the actual window. The profile kernel and released laws are unchanged. -/
theorem windowRisk_limsup_le_of_eventually_tangentL1
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    {X : Type*} [MeasurableSpace X]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : Measure X}
    (K : ProfileKernel κ (TangentL1 μ) (E d))
    (s : X → E p) (J : E p → E d) (W : E d →L[ℝ] E d) (hW : PositiveSemidefinite W)
    {K₀ : Set (E p)}
    (hbdd : BddAbove ((fun h : E p => weightedNorm W (J h)) '' K₀))
    (hK₀ : K₀.Nonempty)
    (T : ℕ → Set (E p))
    (P : ∀ n, E p → Measure (Ω n)) [∀ n h, IsProbabilityMeasure (P n h)]
    (G : ∀ n, E p → Ω n → X → ℝ)
    (hGint : ∀ n h ω, Integrable (G n h ω) μ)
    (hGm : ∀ n h ω, ∫ x, G n h ω x ∂μ = 0)
    (hGmeas : ∀ n h, Measurable fun ω =>
      halfTangentCoordinate (G n h ω) (hGint n h ω) (hGm n h ω))
    (hSint : ∀ h, Integrable (ambientScoreDirection s h) μ)
    (hSm : ∀ h, ∫ x, ambientScoreDirection s h x ∂μ = 0)
    (r R x c : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 1))
    (hR : ∀ᶠ n in atTop, 0 ≤ R n)
    (hwin : ∀ᶠ n in atTop, ∀ u ∈ T n,
      weightedNorm W (J u) ≤ readoutRadius J W K₀ * R n)
    (hJ : ∀ n h, J (r n • h) = r n • J h)
    (hx : Tendsto x atTop (𝓝 0))
    (hF : ∀ᶠ n in atTop, ∀ h ∈ T n, ∫⁻ ω, profileFactor κ
        (r n * ambientNorm μ (fun y => G n h ω y - ambientScoreDirection s h y)) ∂(P n h)
      ≤ ENNReal.ofReal (Real.exp (x n)))
    (hΔ : ∀ᶠ n in atTop, ∀ h ∈ T n, ∫⁻ ω, profileDefect κ
        (r n * ambientNorm μ (fun y => G n h ω y - ambientScoreDirection s h y)) ∂(P n h)
      ≤ ENNReal.ofReal (c n))
    (hRc : Tendsto (fun n => R n ^ 2 * c n) atTop (𝓝 0)) :
    limsup (fun n => ⨆ u ∈ T n, ∫⁻ ω : E d, quadraticLoss W (J u)
      (weightedRadialClip W 0 (readoutRadius J W K₀ * R n) ((r n)⁻¹ • ω))
      ∂(((P n u).map (fun ω => r n •
          halfTangentCoordinate (G n u ω) (hGint n u ω) (hGm n u ω))).bind K.kernel)) atTop
      ≤ ambientScoreSliceRisk K
          (fun h => halfTangentCoordinate (ambientScoreDirection s h) (hSint h) (hSm h))
          J W := by
  let A : E p → TangentL1 μ := fun h =>
    halfTangentCoordinate (ambientScoreDirection s h) (hSint h) (hSm h)
  let H : ∀ n, E p → Ω n → TangentL1 μ := fun n u ω =>
    r n • halfTangentCoordinate (G n u ω) (hGint n u ω) (hGm n u ω)
  let L := readoutRadius J W K₀
  let C := ambientScoreSliceRisk K A J W
  have hH : ∀ n u, Measurable (H n u) :=
    fun n u => (hGmeas n u).const_smul (r n)
  have hrpos : ∀ᶠ n in atTop, 0 < r n := hr.eventually (lt_mem_nhds zero_lt_one)
  have hstep : ∀ᶠ n in atTop,
      (⨆ u ∈ T n, ∫⁻ z, quadraticLoss W (J u)
        (weightedRadialClip W 0 (L * R n) ((r n)⁻¹ • z))
        ∂(((P n u).map (H n u)).bind K.kernel)) ≤
      ENNReal.ofReal ((r n)⁻¹ ^ 2) * C * ENNReal.ofReal (Real.exp (x n)) +
        ENNReal.ofReal (4 * (L * R n) ^ 2) * ENNReal.ofReal (c n) := by
    filter_upwards [hrpos, hR, hwin, hF, hΔ] with n hrn hRn hwn hFn hΔn
    refine iSup_le fun u => iSup_le fun hu => ?_
    rw [← profileRisk_eq_bind K _ _
      (measurable_quadraticLoss_readoutClip W J u (r n) (L * R n))]
    have hA : A (r n • u) = r n • A u :=
      halfTangentCoordinate_scoreDirection_smul s u (r n) (hSint u) (hSm u)
    have hdist : ∀ ω, dist (H n u ω) (r n • A u) =
        r n * ambientNorm μ (fun y => G n u ω y - ambientScoreDirection s u y) :=
      fun ω => halfTangentCoordinate_dist_const_mul _ _
        (hGint n u ω) (hSint u) (hGm n u ω) (hSm u) hrn.le
    refine (profileRisk_ambient_projection_transfer K A J W hW (P n u)
      (H n u) (hH n u) u (r n) L (R n) hrn
      (mul_nonneg (readoutRadius_pos J W hbdd hK₀).le hRn)
      hκ hκ1 (hwn u hu) hA (hJ n u)).trans ?_
    apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ bot_le
      simpa only [hdist] using hFn u hu
    · apply mul_le_mul_of_nonneg_left _ bot_le
      simpa only [hdist] using hΔn u hu
  exact (limsup_le_limsup hstep (by isBoundedDefault) (by isBoundedDefault)).trans
    (le_of_eq (tendsto_twoTermRiskBound C L r R x c hr hx hRc).limsup_eq)


theorem windowRisk_limsup_le_of_slowDiagonal_tangentL1
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {μ : Measure X}
    (K : ProfileKernel κ (TangentL1 μ) (E d))
    (s : X → E p) (J : E p → E d) (W : E d →L[ℝ] E d) (hW : PositiveSemidefinite W)
    {K₀ : Set (E p)}
    (hbdd : BddAbove ((fun h : E p => weightedNorm W (J h)) '' K₀))
    (hK₀ : K₀.Nonempty)
    (T : ℕ → Set (E p))
    (P : ℕ → E p → Measure Ω) [∀ n h, IsProbabilityMeasure (P n h)]
    (G : ℕ → E p → Ω → X → ℝ)
    (hGint : ∀ n h ω, Integrable (G n h ω) μ)
    (hGm : ∀ n h ω, ∫ x, G n h ω x ∂μ = 0)
    (hGmeas : ∀ n h, Measurable fun ω =>
      halfTangentCoordinate (G n h ω) (hGint n h ω) (hGm n h ω))
    (hSint : ∀ h, Integrable (ambientScoreDirection s h) μ)
    (hSm : ∀ h, ∫ x, ambientScoreDirection s h x ∂μ = 0)
    (r R x c : ℕ → ℝ) (hrpos : ∀ n, 0 < r n) (hr : Tendsto r atTop (𝓝 1))
    (hR : ∀ n, 1 ≤ R n)
    (hwin : ∀ n u, u ∈ T n →
      weightedNorm W (J u) ≤ readoutRadius J W K₀ * R n)
    (hJ : ∀ n h, J (r n • h) = r n • J h)
    (hx : Tendsto x atTop (𝓝 0))
    (hF : ∀ n h, ∫⁻ ω, profileFactor κ
        (r n * ambientNorm μ (fun y => G n h ω y - ambientScoreDirection s h y)) ∂(P n h)
      ≤ ENNReal.ofReal (Real.exp (x n)))
    (hΔ : ∀ n h, ∫⁻ ω, profileDefect κ
        (r n * ambientNorm μ (fun y => G n h ω y - ambientScoreDirection s h y)) ∂(P n h)
      ≤ ENNReal.ofReal (c n))
    (hRc : Tendsto (fun n => R n ^ 2 * c n) atTop (𝓝 0)) :
    limsup (fun n => ⨆ u ∈ T n, ∫⁻ ω : E d, quadraticLoss W (J u)
      (weightedRadialClip W 0 (readoutRadius J W K₀ * R n) ((r n)⁻¹ • ω))
      ∂(((P n u).map (fun ω => r n •
          halfTangentCoordinate (G n u ω) (hGint n u ω) (hGm n u ω))).bind K.kernel)) atTop
      ≤ ambientScoreSliceRisk K
          (fun h => halfTangentCoordinate (ambientScoreDirection s h) (hSint h) (hSm h))
          J W := by
  clear hrpos
  exact windowRisk_limsup_le_of_eventually_tangentL1 hκ hκ1 K s J W hW hbdd hK₀ T P G
    hGint hGm hGmeas hSint hSm r R x c hr
    (Eventually.of_forall fun n => zero_le_one.trans (hR n))
    (Eventually.of_forall hwin) hJ hx
    (Eventually.of_forall fun n h _ => hF n h)
    (Eventually.of_forall fun n h _ => hΔ n h) hRc

/-- The same actual histogram estimator has the original τ²-normalized
window risk bound. Error certificates are needed only eventually on the window,
and the sample space is the actual varying-size dataset. -/
theorem histogramProfileEstimator_windowRisk_limsup_le
    {X : Type*} [MeasurableSpace X] {p ℓ : ℕ}
    (P₀ : Measure X) [IsProbabilityMeasure P₀]
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (K : ProfileKernel κ (TangentL1 P₀) (E ℓ))
    (s : X → E p) (J : E p →L[ℝ] E ℓ)
    (W : E ℓ →L[ℝ] E ℓ) (hW : PositiveSemidefinite W)
    {K₀ : Set (E p)}
    (hbdd : BddAbove ((fun h : E p => weightedNorm W (J h)) '' K₀))
    (hK₀ : K₀.Nonempty) (T : ℕ → Set (E p))
    (k : ℕ → ℕ) (f : ∀ n, X → Option (Fin (k n)))
    (hf : ∀ n, Measurable (f n)) (hp : ∀ n c, P₀ ((f n) ⁻¹' {c}) ≠ 0)
    (P : ∀ n, E p → Measure (Dataset X n)) [∀ n u, IsProbabilityMeasure (P n u)]
    (hSint : ∀ h, Integrable (ambientScoreDirection s h) P₀)
    (hSm : ∀ h, ∫ x, ambientScoreDirection s h x ∂P₀ = 0)
    (γ r R x c τ : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 1))
    (hR : ∀ᶠ n in atTop, 0 ≤ R n)
    (hwin : ∀ᶠ n in atTop, ∀ u ∈ T n,
      weightedNorm W (J u) ≤ readoutRadius J W K₀ * R n)
    (hx : Tendsto x atTop (𝓝 0))
    (hF : ∀ᶠ n in atTop, ∀ u ∈ T n,
      ∫⁻ S, profileFactor κ (r n * ambientNorm P₀ (fun y =>
        histogramInput (f n) (fun c => (P₀ ((f n) ⁻¹' {c})).toReal) (γ n) S y -
          ambientScoreDirection s u y)) ∂(P n u) ≤ ENNReal.ofReal (Real.exp (x n)))
    (hΔ : ∀ᶠ n in atTop, ∀ u ∈ T n,
      ∫⁻ S, profileDefect κ (r n * ambientNorm P₀ (fun y =>
        histogramInput (f n) (fun c => (P₀ ((f n) ⁻¹' {c})).toReal) (γ n) S y -
          ambientScoreDirection s u y)) ∂(P n u) ≤ ENNReal.ofReal (c n))
    (hRc : Tendsto (fun n => R n ^ 2 * c n) atTop (𝓝 0))
    (hτ : Tendsto τ atTop atTop) (θ₀ : E p) (ψ : E p → E ℓ)
    (htarget : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u ∈ T n,
      weightedNorm W (τ n • (ψ (θ₀ + (τ n)⁻¹ • u) - ψ θ₀) - J u) ≤ ε) :
    limsup (fun n => ENNReal.ofReal (τ n ^ 2) * ⨆ u ∈ T n,
      mechanismRisk
        (histogramProfileEstimator P₀ (f n) (hf n) (hp n) K (γ n) (r n)
          W (ψ θ₀) (τ n) (readoutRadius J W K₀ * R n) n)
        (P n u) (quadraticLoss W (ψ (θ₀ + (τ n)⁻¹ • u)))) atTop ≤
      ambientScoreSliceRisk K
        (fun h => halfTangentCoordinate (ambientScoreDirection s h) (hSint h) (hSm h)) J W := by
  let pn := fun n c => (P₀ ((f n) ⁻¹' {c})).toReal
  have hnz : ∀ n c, pn n c ≠ 0 := fun n c =>
    ENNReal.toReal_ne_zero.mpr ⟨hp n c, measure_ne_top _ _⟩
  let H : ∀ n, Dataset X n → TangentL1 P₀ := fun n S => r n •
    histogramTangentInput (f n) (hf n) (pn n) (fun _ => rfl) (hnz n) (γ n) S
  have hH : ∀ n, Measurable (H n) := fun n =>
    (measurable_histogramTangentInput (f n) (hf n) (pn n) (fun _ => rfl)
      (hnz n) (γ n)).const_smul (r n)
  let ν := fun n u => ((P n u).map (H n)).bind K.kernel
  haveI : ∀ n u, IsProbabilityMeasure (ν n u) := fun n u => by
    haveI : IsProbabilityMeasure ((P n u).map (H n)) :=
      ⟨by rw [Measure.map_apply (hH n) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    exact inferInstance
  have href := windowRisk_limsup_le_of_eventually_tangentL1 hκ hκ1 K s J W hW
    hbdd hK₀ T P (fun n _ S => histogramInput (f n) (pn n) (γ n) S)
    (fun n _ S => integrable_histogramInput (f n) (hf n) (pn n) (γ n) S)
    (fun n _ S => integral_histogramInput_eq_zero (f n) (hf n) (pn n)
      (fun _ => rfl) (hnz n) (γ n) S)
    (fun n _ => measurable_histogramTangentInput (f n) (hf n) (pn n)
      (fun _ => rfl) (hnz n) (γ n)) hSint hSm r R x c hr hR hwin
    (fun n u => map_smul J (r n) u) hx hF hΔ hRc
  have htrue := histogramTargetReconstruction_limsup_le_of_uniform hW ν
    (fun n z => weightedRadialClip W 0 (readoutRadius J W K₀ * R n) ((r n)⁻¹ • z))
    (fun n => (weightedRadialClip_measurable W 0 _).comp
      (measurable_const.fun_smul measurable_id)) θ₀ ψ J τ T _ htarget href
  simp_rw [quadraticLoss_smul_add] at htrue
  refine le_trans (le_of_eq (Filter.limsup_congr ?_)) htrue
  filter_upwards [hτ.eventually_gt_atTop 0] with n hn
  simp_rw [ENNReal.mul_iSup]
  refine iSup_congr fun u => iSup_congr fun hu => ?_
  exact histogramProfileEstimator_normalizedRisk P₀ (f n) (hf n) (hp n) K (γ n) (r n)
    W (ψ θ₀) (ψ (θ₀ + (τ n)⁻¹ • u)) (τ n) _ hn.ne' (P n u)


/-- **The manuscript's window `T n = {u | ‖u‖ ≤ R n}`.**  For a readout map `J`
that is dominated by `Λ_J ‖·‖` (for a linear `J` this is the operator-norm
bound, with `K₀` the unit ball), the readout ball of radius `Λ_J R n` contains
the Euclidean window, so the window-uniform bound of
`windowRisk_limsup_le_of_slowDiagonal_tangentL1` applies verbatim. -/
theorem windowRisk_limsup_le_of_euclideanWindow
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {μ : Measure X}
    (K : ProfileKernel κ (TangentL1 μ) (E d))
    (s : X → E p) (J : E p → E d) (W : E d →L[ℝ] E d) (hW : PositiveSemidefinite W)
    {K₀ : Set (E p)}
    (hbdd : BddAbove ((fun h : E p => weightedNorm W (J h)) '' K₀))
    (hK₀ : K₀.Nonempty)
    (P : ℕ → E p → Measure Ω) [∀ n h, IsProbabilityMeasure (P n h)]
    (G : ℕ → E p → Ω → X → ℝ)
    (hGint : ∀ n h ω, Integrable (G n h ω) μ)
    (hGm : ∀ n h ω, ∫ x, G n h ω x ∂μ = 0)
    (hGmeas : ∀ n h, Measurable fun ω =>
      halfTangentCoordinate (G n h ω) (hGint n h ω) (hGm n h ω))
    (hSint : ∀ h, Integrable (ambientScoreDirection s h) μ)
    (hSm : ∀ h, ∫ x, ambientScoreDirection s h x ∂μ = 0)
    (r R x c : ℕ → ℝ) (hrpos : ∀ n, 0 < r n) (hr : Tendsto r atTop (𝓝 1))
    (hR : ∀ n, 1 ≤ R n)
    (hJle : ∀ u : E p, weightedNorm W (J u) ≤ readoutRadius J W K₀ * ‖u‖)
    (hJ : ∀ n h, J (r n • h) = r n • J h)
    (hx : Tendsto x atTop (𝓝 0))
    (hF : ∀ n h, ∫⁻ ω, profileFactor κ
        (r n * ambientNorm μ (fun y => G n h ω y - ambientScoreDirection s h y)) ∂(P n h)
      ≤ ENNReal.ofReal (Real.exp (x n)))
    (hΔ : ∀ n h, ∫⁻ ω, profileDefect κ
        (r n * ambientNorm μ (fun y => G n h ω y - ambientScoreDirection s h y)) ∂(P n h)
      ≤ ENNReal.ofReal (c n))
    (hRc : Tendsto (fun n => R n ^ 2 * c n) atTop (𝓝 0)) :
    limsup (fun n => ⨆ u ∈ {u : E p | ‖u‖ ≤ R n}, ∫⁻ ω : E d, quadraticLoss W (J u)
      (weightedRadialClip W 0 (readoutRadius J W K₀ * R n) ((r n)⁻¹ • ω))
      ∂(((P n u).map (fun ω => r n •
          halfTangentCoordinate (G n u ω) (hGint n u ω) (hGm n u ω))).bind K.kernel)) atTop
      ≤ ambientScoreSliceRisk K
          (fun h => halfTangentCoordinate (ambientScoreDirection s h) (hSint h) (hSm h))
          J W := by
  refine windowRisk_limsup_le_of_slowDiagonal_tangentL1 hκ hκ1 K s J W hW hbdd hK₀
    (fun n => {u : E p | ‖u‖ ≤ R n}) P G hGint hGm hGmeas hSint hSm r R x c hrpos hr
    hR (fun n u hu => ?_) hJ hx hF hΔ hRc
  exact (hJle u).trans (mul_le_mul_of_nonneg_left hu
    (le_of_lt (readoutRadius_pos J W hbdd hK₀)))

/-! ## Choosing the kernel: `𝔠(W)` and `ξ ↓ 0`

The manuscript fixes `ξ > 0` and picks `K` with `𝔉_{J,W}(K) ≤ 𝔠(W) + ξ`, where
`𝔠(W) = ⨅ K, 𝔉_{J,W}(K)` is `ambientProfileConstant`.  The infimum is over a
nonempty family, so the choice is by `le_iInf`; the degenerate case
`𝔠(W) = ⊤` (where `𝔠 + ξ = 𝔠` and no such `K` need exist) is excluded by
`𝔠(W) < ⊤`, the manuscript's `𝔠(W) < ∞`. -/

theorem exists_kernel_scoreSliceRisk_le_ambientProfileConstant_add
    {κ : ℝ} {V : Type*} [MeasurableSpace V] [PseudoMetricSpace V]
    (A : E p → V) (J : E p → E d) (W : E d →L[ℝ] E d)
    (hfinite : ambientProfileConstant κ A J W < ⊤) (ξ : ℝ) (hξ : 0 < ξ) :
    ∃ K : ProfileKernel κ V (E d),
      ambientScoreSliceRisk K A J W ≤
        ambientProfileConstant κ A J W + ENNReal.ofReal ξ := by
  by_contra hcon
  simp only [not_exists, not_le] at hcon
  have hle : ambientProfileConstant κ A J W + ENNReal.ofReal ξ ≤
      ambientProfileConstant κ A J W := by
    unfold ambientProfileConstant
    refine le_iInf fun K => (hcon K).le
  exact absurd (ENNReal.lt_add_right hfinite.ne (ENNReal.ofReal_pos.mpr hξ).ne')
    (not_lt.mpr hle)

/-! ## `thm:privacy-regime-attainment`, last step -/

/-- **The last step of `thm:privacy-regime-attainment`.**  For every `ξ > 0`
there is a profile kernel `K` whose ambient score-slice risk is within `ξ` of
the profile constant `𝔠(W) = ambientProfileConstant κ A J W`, and for which the
actual estimator `ψ̂_n = ψ(θ₀) + Ū_{n,m_n,R_n}/τ_n` attains

  `limsup_n sup_{u ∈ T n} E quadraticLoss W (τ_n ψ(θ₀ + u/τ_n)) (τ_n ψ̂_n)
      ≤ 𝔉_{J,W}(K)`,

with the same window `T n` and the same (kernel-independent) slow-diagonal
hypotheses as the assembly.  The target expansion is consumed in its literal
`∀ ε > 0` form. -/
theorem exists_kernel_estimatorRisk_limsup_le
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {μ : Measure X}
    (s : X → E p) (J : E p →L[ℝ] E d) (W : E d →L[ℝ] E d) (hW : PositiveSemidefinite W)
    {K₀ : Set (E p)}
    (hbdd : BddAbove ((fun h : E p => weightedNorm W (J h)) '' K₀))
    (hK₀ : K₀.Nonempty)
    (T : ℕ → Set (E p))
    (P : ℕ → E p → Measure Ω) [∀ n h, IsProbabilityMeasure (P n h)]
    (G : ℕ → E p → Ω → X → ℝ)
    (hGint : ∀ n h ω, Integrable (G n h ω) μ)
    (hGm : ∀ n h ω, ∫ x, G n h ω x ∂μ = 0)
    (hGmeas : ∀ n h, Measurable fun ω =>
      halfTangentCoordinate (G n h ω) (hGint n h ω) (hGm n h ω))
    (hSint : ∀ h, Integrable (ambientScoreDirection s h) μ)
    (hSm : ∀ h, ∫ x, ambientScoreDirection s h x ∂μ = 0)
    (r R x c : ℕ → ℝ) (hrpos : ∀ n, 0 < r n) (hr : Tendsto r atTop (𝓝 1))
    (hR : ∀ n, 1 ≤ R n)
    (hwin : ∀ n u, u ∈ T n →
      weightedNorm W (J u) ≤ readoutRadius J W K₀ * R n)
    (hx : Tendsto x atTop (𝓝 0))
    (hF : ∀ n h, ∫⁻ ω, profileFactor κ
        (r n * ambientNorm μ (fun y => G n h ω y - ambientScoreDirection s h y)) ∂(P n h)
      ≤ ENNReal.ofReal (Real.exp (x n)))
    (hΔ : ∀ n h, ∫⁻ ω, profileDefect κ
        (r n * ambientNorm μ (fun y => G n h ω y - ambientScoreDirection s h y)) ∂(P n h)
      ≤ ENNReal.ofReal (c n))
    (hRc : Tendsto (fun n => R n ^ 2 * c n) atTop (𝓝 0))
    (τ : ℕ → ℝ) (θ₀ : E p) (ψ : E p → E d)
    (htarget : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u ∈ T n,
      weightedNorm W (τ n • (ψ (θ₀ + (τ n)⁻¹ • u) - ψ θ₀) - J u) ≤ ε)
    (hfinite : ambientProfileConstant κ
      (fun h => halfTangentCoordinate (ambientScoreDirection s h) (hSint h) (hSm h))
      (fun h => J h) W < ⊤)
    (ξ : ℝ) (hξ : 0 < ξ) :
    ∃ K : ProfileKernel κ (TangentL1 μ) (E d),
      ambientScoreSliceRisk K
          (fun h => halfTangentCoordinate (ambientScoreDirection s h) (hSint h) (hSm h))
          (fun h => J h) W ≤
        ambientProfileConstant κ
          (fun h => halfTangentCoordinate (ambientScoreDirection s h) (hSint h) (hSm h))
          (fun h => J h) W + ENNReal.ofReal ξ ∧
      limsup (fun n => ⨆ u ∈ T n, ∫⁻ ω : E d,
        quadraticLoss W (τ n • ψ (θ₀ + (τ n)⁻¹ • u))
          (τ n • ψ θ₀ +
            weightedRadialClip W 0 (readoutRadius J W K₀ * R n) ((r n)⁻¹ • ω))
        ∂(((P n u).map (fun ω => r n •
            halfTangentCoordinate (G n u ω) (hGint n u ω) (hGm n u ω))).bind K.kernel)) atTop
        ≤ ambientScoreSliceRisk K
            (fun h => halfTangentCoordinate (ambientScoreDirection s h) (hSint h) (hSm h))
            (fun h => J h) W := by
  obtain ⟨K, hK⟩ := exists_kernel_scoreSliceRisk_le_ambientProfileConstant_add
    (p := p) (d := d)
    (fun h => halfTangentCoordinate (ambientScoreDirection s h) (hSint h) (hSm h))
    (fun h => J h) W hfinite ξ hξ
  refine ⟨K, hK, ?_⟩
  have hH : ∀ n u, Measurable (fun ω => r n •
      halfTangentCoordinate (G n u ω) (hGint n u ω) (hGm n u ω)) :=
    fun n u => (hGmeas n u).const_smul (r n)
  haveI : ∀ n u, IsProbabilityMeasure
      ((((P n u).map (fun ω => r n •
          halfTangentCoordinate (G n u ω) (hGint n u ω) (hGm n u ω)))).bind K.kernel) :=
    fun n u => by
      haveI hmap : IsProbabilityMeasure ((P n u).map (fun ω => r n •
          halfTangentCoordinate (G n u ω) (hGint n u ω) (hGm n u ω))) :=
        ⟨by rw [Measure.map_apply (hH n u) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
      infer_instance
  exact histogramTargetReconstruction_limsup_le_of_uniform (Ω := fun _ : ℕ => E d) hW
    (fun n u => (((P n u).map (fun ω => r n •
      halfTangentCoordinate (G n u ω) (hGint n u ω) (hGm n u ω)))).bind K.kernel)
    (fun n ω => weightedRadialClip W 0 (readoutRadius J W K₀ * R n) ((r n)⁻¹ • ω))
    (fun n => (weightedRadialClip_measurable W 0 _).comp
      (measurable_const.fun_smul measurable_id))
    θ₀ ψ J τ T _ htarget
    (windowRisk_limsup_le_of_slowDiagonal_tangentL1 hκ hκ1 K s (fun h => J h) W hW
      hbdd hK₀ T P G hGint hGm hGmeas hSint hSm r R x c hrpos hr hR hwin
      (fun n h => map_smul J (r n) h) hx hF hΔ hRc)

/-- **`eq:privacy-regime-attainment` in its single-inequality form.**  The two
conjuncts of `exists_kernel_estimatorRisk_limsup_le` combine to

  `limsup_n sup_{u ∈ T n} E quadraticLoss W (τ_n ψ(θ₀ + u/τ_n)) (τ_n ψ̂_n)
      ≤ 𝔠(W) + ξ`,

which is the manuscript's final display with `𝔠(W) = ambientProfileConstant`
and the estimator `ψ̂_n` of the chosen kernel `K`.  The `ξ` is outermost and
`K` depends on it; `sup_u` is never interchanged with `limsup_n`. -/
theorem exists_kernel_estimatorRisk_limsup_le_ambientProfileConstant
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {μ : Measure X}
    (s : X → E p) (J : E p →L[ℝ] E d) (W : E d →L[ℝ] E d) (hW : PositiveSemidefinite W)
    {K₀ : Set (E p)}
    (hbdd : BddAbove ((fun h : E p => weightedNorm W (J h)) '' K₀))
    (hK₀ : K₀.Nonempty)
    (T : ℕ → Set (E p))
    (P : ℕ → E p → Measure Ω) [∀ n h, IsProbabilityMeasure (P n h)]
    (G : ℕ → E p → Ω → X → ℝ)
    (hGint : ∀ n h ω, Integrable (G n h ω) μ)
    (hGm : ∀ n h ω, ∫ x, G n h ω x ∂μ = 0)
    (hGmeas : ∀ n h, Measurable fun ω =>
      halfTangentCoordinate (G n h ω) (hGint n h ω) (hGm n h ω))
    (hSint : ∀ h, Integrable (ambientScoreDirection s h) μ)
    (hSm : ∀ h, ∫ x, ambientScoreDirection s h x ∂μ = 0)
    (r R x c : ℕ → ℝ) (hrpos : ∀ n, 0 < r n) (hr : Tendsto r atTop (𝓝 1))
    (hR : ∀ n, 1 ≤ R n)
    (hwin : ∀ n u, u ∈ T n →
      weightedNorm W (J u) ≤ readoutRadius J W K₀ * R n)
    (hx : Tendsto x atTop (𝓝 0))
    (hF : ∀ n h, ∫⁻ ω, profileFactor κ
        (r n * ambientNorm μ (fun y => G n h ω y - ambientScoreDirection s h y)) ∂(P n h)
      ≤ ENNReal.ofReal (Real.exp (x n)))
    (hΔ : ∀ n h, ∫⁻ ω, profileDefect κ
        (r n * ambientNorm μ (fun y => G n h ω y - ambientScoreDirection s h y)) ∂(P n h)
      ≤ ENNReal.ofReal (c n))
    (hRc : Tendsto (fun n => R n ^ 2 * c n) atTop (𝓝 0))
    (τ : ℕ → ℝ) (θ₀ : E p) (ψ : E p → E d)
    (htarget : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u ∈ T n,
      weightedNorm W (τ n • (ψ (θ₀ + (τ n)⁻¹ • u) - ψ θ₀) - J u) ≤ ε)
    (hfinite : ambientProfileConstant κ
      (fun h => halfTangentCoordinate (ambientScoreDirection s h) (hSint h) (hSm h))
      (fun h => J h) W < ⊤)
    (ξ : ℝ) (hξ : 0 < ξ) :
    ∃ K : ProfileKernel κ (TangentL1 μ) (E d),
      limsup (fun n => ⨆ u ∈ T n, ∫⁻ ω : E d,
        quadraticLoss W (τ n • ψ (θ₀ + (τ n)⁻¹ • u))
          (τ n • ψ θ₀ +
            weightedRadialClip W 0 (readoutRadius J W K₀ * R n) ((r n)⁻¹ • ω))
        ∂(((P n u).map (fun ω => r n •
            halfTangentCoordinate (G n u ω) (hGint n u ω) (hGm n u ω))).bind K.kernel)) atTop
        ≤ ambientProfileConstant κ
            (fun h => halfTangentCoordinate (ambientScoreDirection s h) (hSint h) (hSm h))
            (fun h => J h) W + ENNReal.ofReal ξ := by
  obtain ⟨K, hK, hlim⟩ := exists_kernel_estimatorRisk_limsup_le hκ hκ1 s J W hW hbdd hK₀ T
    P G hGint hGm hGmeas hSint hSm r R x c hrpos hr hR hwin hx hF hΔ hRc τ θ₀ ψ
    htarget hfinite ξ hξ
  exact ⟨K, hlim.trans hK⟩

end FormalDP
