import FormalDP.Papers.PreciseEfficiency.Efficiency.DP.CountPartitionRisk
import FormalDP.Papers.PreciseEfficiency.Efficiency.DP.ProjectiveEndpoints
import FormalDP.Papers.PreciseEfficiency.Setup.DPFiniteProfileJointLimit
import FormalDP.Papers.PreciseEfficiency.LowerBounds.DP.AmbientMinimax
import FormalDP.Papers.PreciseEfficiency.Setup.DPWindows
import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.HistogramFinalAttainment
import FormalDP.PrivateStatistics.Risk.ApproximateDP
import FormalDP.Statistics.DensityModels.CentralL1FromC1

/-!
# Privacy-regime efficiency and actual attaining estimators

`CentralL1DensityModel.exists_privacyRegime_efficiency_attaining_sequence`
proves `thm:privacy-regime-efficiency` and `thm:privacy-regime-attainment` under
central L¹ regularity and local identifiability. It constructs one calibrated
count estimator and one slow score window, with exact DP at every sample size,
all displayed neighborhoods inside the original parameter domain, and convergence
of both the actual worst-case risk and the infimum over all private estimators.

The construction consumes the actual canonical projective upper bound and the
λ=0 ambient-constant identity. It changes coordinates from σ to 1/τ by the
exact radius factor τσ, which tends to one, and transfers risk normalization
using σ²τ²→1. The actual mechanism remains the same. The all-mechanism lower
bound is evaluated on this very window. A finite prefix is assigned radius
zero to retain domain inclusion for every index without changing either limit.

`CentralL1DensityModel.exists_histogram_implementation` also implements every
specified ambient profile kernel by the original histogram estimator. Partitions,
the diverging index, and the score window are selected before the kernel. The
central L¹ model supplies the true iid error bounds and nonlinear target remainder;
no mechanism, error certificate, output limit, or risk bound is supplied.
The same estimator has original-budget privacy at every index and is exactly
constant when the calibrated step is zero. The `..._with_errors` entrypoint
also returns the three uniform histogram/profile error limits on that same window.

The earlier order-theoretic and histogram display interfaces remain available,
with their supplied mechanisms, laws, and upper bounds explicit. They are not
used as substitutes for the constructed attaining sequence. Infinite risks,
κ=0/1, zero-dimensional targets, and finite zero-budget prefixes are retained.
This gives existence of a sufficiently slow expanding window, not attainment
on every arbitrary diverging window.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace FormalDP

/-! ## Step 1: pure order-theoretic squeeze on `ℝ≥0∞` -/

/-- A constant is below `a` as soon as it is below `a + ξ` for every `ξ > 0`.
The `ℝ≥0∞`-valued version of `le_of_forall_pos_le_add`, with no finiteness
hypothesis on `a`: the degenerate case `a = ⊤` is vacuous, and `a < ⊤` is
handled by `ENNReal.le_of_forall_pos_le_add`. -/
theorem le_of_forall_pos_ofReal_add_le {a c : ℝ≥0∞}
    (h : ∀ ξ : ℝ, 0 < ξ → c ≤ a + ENNReal.ofReal ξ) : c ≤ a :=
  ENNReal.le_of_forall_pos_le_add fun ε hε _ => by
    simpa using h (ε : ℝ) (by exact_mod_cast hε)

/-- If a sequence is dominated by sequences whose `limsup` is at most `a + ξ`
for every `ξ > 0`, then its own `limsup` is at most `a`.  This is the form in
which the attaining estimators of `thm:privacy-regime-attainment` are consumed:
one dominating sequence per `ξ`, with the `ξ` outermost. -/
theorem limsup_le_of_forall_exists_le_ofReal_add {f : ℕ → ℝ≥0∞} {a : ℝ≥0∞}
    (h : ∀ ξ : ℝ, 0 < ξ → ∃ g : ℕ → ℝ≥0∞,
      (∀ n, f n ≤ g n) ∧ limsup g atTop ≤ a + ENNReal.ofReal ξ) :
    limsup f atTop ≤ a := by
  refine le_of_forall_pos_ofReal_add_le fun ξ hξ => ?_
  obtain ⟨g, hfg, hg⟩ := h ξ hξ
  exact (limsup_le_limsup (Eventually.of_forall hfg) (by isBoundedDefault)
    (by isBoundedDefault)).trans hg

/-- A single sequence with `limsup ≤ a + ξ` for every `ξ > 0`, together with the
`liminf` lower bound at `a`, has an exact limit `a`.  This is
`eq:privacy-regime-efficiency` in the one-sequence form: the manuscript's
`lim` in place of `liminf`/`limsup`. -/
theorem tendsto_of_le_liminf_of_limsup_le_ofReal_add {f : ℕ → ℝ≥0∞} {a : ℝ≥0∞}
    (hlow : a ≤ liminf f atTop)
    (hup : ∀ ξ : ℝ, 0 < ξ → limsup f atTop ≤ a + ENNReal.ofReal ξ) :
    Tendsto f atTop (𝓝 a) :=
  tendsto_of_le_liminf_of_limsup_le hlow
    (le_of_forall_pos_ofReal_add_le hup) (by isBoundedDefault) (by isBoundedDefault)

/-- **Order-theoretic core of `thm:privacy-regime-efficiency`.**  A `liminf`
lower bound at the constant `a`, together with, for every `ξ > 0`, a dominating
sequence whose `limsup` is at most `a + ξ`, force `f` to converge to `a`.

The dominating sequences model the normalized risks of the attaining private
estimators: the infimum over the privacy class is pointwise below each of its
members, so `f n ≤ g n`.  No boundedness, finiteness or
`limsup`/`sup`-interchange hypothesis is needed: `ℝ≥0∞` is a complete lattice,
so `limsup_le_limsup` is unconditional. -/
theorem tendsto_of_le_liminf_of_forall_exists_limsup_le {f : ℕ → ℝ≥0∞} {a : ℝ≥0∞}
    (hlow : a ≤ liminf f atTop)
    (hup : ∀ ξ : ℝ, 0 < ξ → ∃ g : ℕ → ℝ≥0∞,
      (∀ n, f n ≤ g n) ∧ limsup g atTop ≤ a + ENNReal.ofReal ξ) :
    Tendsto f atTop (𝓝 a) :=
  tendsto_of_le_liminf_of_limsup_le hlow
    (limsup_le_of_forall_exists_le_ofReal_add hup)
    (by isBoundedDefault) (by isBoundedDefault)

/-- The convergence above records that both one-sided limits equal `a`; in
particular the `liminf` (the lower bound) is attained, not merely bounded. -/
theorem liminf_eq_limsup_eq_of_le_liminf_of_forall_exists_limsup_le
    {f : ℕ → ℝ≥0∞} {a : ℝ≥0∞}
    (hlow : a ≤ liminf f atTop)
    (hup : ∀ ξ : ℝ, 0 < ξ → ∃ g : ℕ → ℝ≥0∞,
      (∀ n, f n ≤ g n) ∧ limsup g atTop ≤ a + ENNReal.ofReal ξ) :
    liminf f atTop = a ∧ limsup f atTop = a :=
  let hlim := tendsto_of_le_liminf_of_forall_exists_limsup_le hlow hup
  ⟨hlim.liminf_eq, hlim.limsup_eq⟩

/-! ## Step 1b: shape identification

`exists_kernel_estimatorRisk_limsup_le_ambientProfileConstant` bounds a
`limsup` of the *scaled* window display

  `⨆ u ∈ T n, ∫⁻ ω, quadraticLoss W (τ n • ψ (θ₀ + τ n⁻¹ • u)) (τ n • ψ θ₀ + D n u ω) ∂ν n u`,

whereas `eq:privacy-regime-efficiency` — and the lower bound
`ambientProfileConstant_le_privacy_q0_minimax_liminf` — speak about
`τ n ^ 2` times the *unscaled* worst-case risk of an estimator
`ψ̂ n = ψ θ₀ + τ n⁻¹ • Z`.  The two are the same quantity: the estimator
`τ n • ψ̂ n` against the scaled target `τ n • ψ θ` is exactly `τ n ^ 2` times
the loss of `ψ̂ n` against `ψ θ` (`quadraticLoss_smul_add` in its normalized
form), and `u ↦ θ₀ + τ n⁻¹ • u` is the defining parameterization of
`scoreHalfTangentWindow`.  This section supplies the two algebraic steps; the
`iSup` reindexing is in
`CentralL1DensityModel.ofReal_sq_mul_worstCaseQuadraticRisk_le_windowSup`. -/

/-- Strict positivity implies positive semidefiniteness for the weighted loss.
A convenience bridge, since the lower bound asks for `W ≻ 0` while the
attainment display only needs `W ⪰ 0`. -/
theorem positiveSemidefinite_of_positiveDefinite {m : ℕ} {W : E m →L[ℝ] E m}
    (hW : PositiveDefinite W) : PositiveSemidefinite W :=
  ⟨hW.1, fun h => by
    rcases eq_or_ne h 0 with rfl | hh
    · simp
    · exact (hW.2 h hh).le⟩

/-- **The normalization identity.**  The `τ ^ 2`-scaled loss at the
unscaled pair `(a, z)` is the loss at the scaled pair `(τ • a, τ • z)`:
`τ² ‖z - a‖²_W = ‖τ z - τ a‖²_W`.  This is `quadraticLoss_smul_add` cleared of
the estimator offset, and it is what turns the paper's `τ n ^ 2 ·`-normalized
minimax risk into the assembly's display. -/
theorem ofReal_sq_mul_quadraticLoss_eq {m : ℕ} (W : E m →L[ℝ] E m)
    (hW : PositiveSemidefinite W) (a z : E m) (τ : ℝ) :
    ENNReal.ofReal (τ ^ 2) * quadraticLoss W a z = quadraticLoss W (τ • a) (τ • z) := by
  rw [quadraticLoss_eq_ofReal_weightedNorm_sq W hW a z,
    quadraticLoss_eq_ofReal_weightedNorm_sq W hW (τ • a) (τ • z)]
  have hnorm : weightedNorm W (τ • z - τ • a) ^ 2 =
      τ ^ 2 * weightedNorm W (z - a) ^ 2 := by
    have hv : τ • z - τ • a = τ • (z - a) := by rw [smul_sub]
    rw [hv, weightedNorm_sq W hW, weightedNorm_sq W hW, map_smul, real_inner_smul_left,
      real_inner_smul_right]
    ring
  rw [hnorm, ← ENNReal.ofReal_mul (by positivity)]

/-- **The normalization identity, integrated.**  If the release `ω` carries the
estimator output through `z ↦ ψ θ₀ + τ⁻¹ • z`, the `τ ^ 2`-scaled risk of the
estimator equals the unscaled loss of the scaled estimator `τ • ψ̂` against the
scaled target `τ • ψ θ`.  The hypothesis is exactly the output-law
identification: `ν.map (ψ θ₀ + τ⁻¹ • ·)` is the law of `ψ̂ n`. -/
theorem ofReal_sq_mul_lintegral_eq_of_map_eq {p m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    (ψ : E p → E m) (θ₀ θ : E p) (τ : ℝ) (hτ : τ ≠ 0)
    (ν : Measure Ω) (D : Ω → E m) (hD : Measurable D) :
    ENNReal.ofReal (τ ^ 2) *
        ∫⁻ z, quadraticLoss W (ψ θ) z ∂(ν.map (fun ω => ψ θ₀ + τ⁻¹ • D ω))
      = ∫⁻ ω, quadraticLoss W (τ • ψ θ) (τ • ψ θ₀ + D ω) ∂ν := by
  have hD' : Measurable (fun ω : Ω => τ⁻¹ • D ω) := hD.const_smul τ⁻¹
  have hg : Measurable (fun ω : Ω => ψ θ₀ + τ⁻¹ • D ω) := measurable_const.add hD'
  rw [lintegral_map (measurable_quadraticLoss W (ψ θ)) hg]
  rw [← lintegral_const_mul' (ENNReal.ofReal (τ ^ 2))
    (fun ω => quadraticLoss W (ψ θ) (ψ θ₀ + τ⁻¹ • D ω)) ENNReal.ofReal_ne_top]
  refine lintegral_congr fun ω => ?_
  rw [ofReal_sq_mul_quadraticLoss_eq W hW (ψ θ) (ψ θ₀ + τ⁻¹ • D ω) τ]
  congr 1
  rw [smul_add, smul_smul, mul_inv_cancel₀ hτ, one_smul]

/-! ## Step 1c: the score window is a Euclidean window

The manuscript's window of `eq:privacy-local-parameter-set` is the score ball

  `T n = {u : E p | q₀(u) ≤ R n}`,   `q₀(u) = ‖scoreHalfTangentCoordinate u‖`,

whereas the Euclidean-window corollary
`windowRisk_limsup_le_of_euclideanWindow` controls the *Euclidean* ball
`{u | ‖u‖ ≤ ρ n}`.  The two are commensurable in the easy direction: `q₀` is a
homogeneous seminorm, so if its unit ball is bounded in `E p` — the
manuscript's `C₀ = sup_{q₀(h) ≤ 1} ‖h‖₂ < ∞` — then `‖h‖ ≤ C₀ · q₀(h)` for
every `h`, and therefore

  `{u | q₀(u) ≤ R n} ⊆ {u | ‖u‖ ≤ C₀ · R n}`.

The score ball is a **subset** of the Euclidean ball of radius `C₀ R n`, not a
superset.  Consequently a `limsup` bound over the (larger) Euclidean window
restricts to the score window verbatim, and no bound of the form
`‖J u‖ ≤ Λ_J ‖scoreHalfTangentCoordinate u‖` — which is what passing in the
opposite direction would require, and which fails for a general linear readout
`J` in half-L¹ coordinates — is ever needed.  This is the step that puts the
Euclidean-window corollary on the manuscript’s window. -/

/-- A `limsup` of window suprema is monotone in the window. -/
theorem limsup_windowSup_le_of_subset {p : ℕ} {F : ℕ → E p → ℝ≥0∞}
    {T T' : ℕ → Set (E p)} (hsub : ∀ n, T n ⊆ T' n) :
    limsup (fun n => ⨆ u ∈ T n, F n u) atTop
      ≤ limsup (fun n => ⨆ u ∈ T' n, F n u) atTop := by
  refine limsup_le_limsup (Eventually.of_forall fun n => ?_) (by isBoundedDefault)
    (by isBoundedDefault)
  exact iSup_le fun u => iSup_le fun hu =>
    le_iSup_of_le u (le_iSup_of_le (hsub n hu) le_rfl)

namespace CentralL1DensityModel

-- `hslow` records the manuscript's `R n / τ n → 0` regime condition; it is not
-- consumed by the assembly (the slowness enters through `hup`).
set_option linter.unusedVariables false

/-! ## Step 2: `eq:privacy-regime-efficiency` -/

/-! ## Step 1b (continued): the window `iSup` reindexing

The tangent window used by `scoreHalfTangentWindow` is the score ball
`T n = {u | ‖scoreHalfTangentCoordinate u‖ ≤ R n}`, and `Θ n` is its image
under `u ↦ θ₀ + τ n⁻¹ • u`.  That map is *surjective onto* `Θ n` by the very
definition of `scoreHalfTangentWindow` (and injective when `τ n ≠ 0`), so the
`sup` over `Θ n` of the `τ n ^ 2`-normalized risk is dominated by the `sup`
over the whole score ball of the assembly's display: the score ball may contain
tangent vectors whose translated point falls outside `U`, and those only
enlarge the sup.  This is the step that lets the infimum over exact-DP
estimators be compared with the `limsup` bound of one kernel. -/

/-- **The window reindexing.**  For a fixed stage, if the estimator kernel `M`
has output law `ν u .map (ψ θ₀ + τ⁻¹ • ·)` at every score-ball tangent
coordinate `u` that maps into `U`, then the `τ ^ 2`-normalized worst-case risk
over the manuscript's window `Θ n` is at most the window sup of the assembly's
display. -/
theorem ofReal_sq_mul_worstCaseQuadraticRisk_le_windowSup
    {X : Type*} [MeasurableSpace X]
    {p d : ℕ} {μ : Measure X} {U : Set (E p)}
    (M₀ : CentralL1DensityModel μ U)
    [MeasurableSpace (TangentL1 M₀.centerLaw)]
    [BorelSpace (TangentL1 M₀.centerLaw)]
    (ψ : E p → E d) (W : E d →L[ℝ] E d) (hW : PositiveSemidefinite W)
    {n : ℕ} (M : EstimatorKernel X n d)
    (ν : E p → Measure (E d)) (D : E p → E d → E d) (hD : ∀ u, Measurable (D u))
    (τ R : ℝ) (hτ : τ ≠ 0)
    (hidLaw : ∀ (u : E p) (_ : ‖M₀.scoreHalfTangentCoordinate u‖ ≤ R)
        (hmem : M₀.center + τ⁻¹ • u ∈ U),
      iidOutputLaw M (M₀.modelLaw ⟨M₀.center + τ⁻¹ • u, hmem⟩)
        = (ν u).map (fun ω => ψ M₀.center + τ⁻¹ • D u ω)) :
    ENNReal.ofReal (τ ^ 2) *
      worstCaseQuadraticRisk M₀.modelLaw (fun θ : U => ψ θ.val) M W
        (M₀.scoreHalfTangentWindow (fun _ => R) (fun _ => τ) n)
    ≤ ⨆ u ∈ {u : E p | ‖M₀.scoreHalfTangentCoordinate u‖ ≤ R},
        ∫⁻ ω, quadraticLoss W (τ • ψ (M₀.center + τ⁻¹ • u)) (τ • ψ M₀.center + D u ω)
          ∂(ν u) := by
  unfold worstCaseQuadraticRisk
  rw [ENNReal.mul_iSup]
  refine iSup_le fun θ => ?_
  obtain ⟨u, hu, heq⟩ := θ.property
  have hmem : M₀.center + τ⁻¹ • u ∈ U := by rw [← heq]; exact θ.val.property
  have hsub : θ.val = (⟨M₀.center + τ⁻¹ • u, hmem⟩ : U) := Subtype.ext heq
  have key : ENNReal.ofReal (τ ^ 2) *
      iidQuadraticRisk M₀.modelLaw (fun θ : U => ψ θ.val) M W θ.val
      = ENNReal.ofReal (τ ^ 2) *
        ∫⁻ z, quadraticLoss W (ψ (M₀.center + τ⁻¹ • u)) z
          ∂(ν u).map (fun ω => ψ M₀.center + τ⁻¹ • D u ω) := by
    rw [iidQuadraticRisk_output, hsub, hidLaw u hu hmem]
  refine key.trans_le ?_
  rw [ofReal_sq_mul_lintegral_eq_of_map_eq W hW ψ M₀.center
    (M₀.center + τ⁻¹ • u) τ hτ (ν u) (D u) (hD u)]
  exact le_iSup_of_le u (le_iSup_of_le hu le_rfl)

/-! ## Step 1c (continued): `C₀`, homogeneity, and the window transfer -/

/-- **Homogeneity of the score profile.**  `q₀(c • h) = |c| · q₀(h)`: the score
coordinate is `halfTangentCoordinate` of the score direction, and the latter is
the factor `1/2` in front of an `L¹` class, hence exactly homogeneous.  This is
the seminorm property that turns the manuscript's `C₀ = sup_{q₀(h) ≤ 1} ‖h‖₂`
into the domination `‖h‖₂ ≤ C₀ · q₀(h)`. -/
theorem scoreHalfTangentCoordinate_norm_smul {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {p : ℕ} {U : Set (E p)} (M : CentralL1DensityModel μ U)
    (c : ℝ) (h : E p) :
    ‖M.scoreHalfTangentCoordinate (c • h)‖
      = |c| * ‖M.scoreHalfTangentCoordinate h‖ := by
  rw [M.scoreHalfTangentCoordinate_norm (c • h), M.scoreHalfTangentCoordinate_norm h]
  have hfun : (fun x => |⟪M.score x, c • h⟫|)
      = fun x => |c| * |⟪M.score x, h⟫| := by
    funext x
    rw [real_inner_smul_right, abs_mul]
  rw [hfun, integral_const_mul]
  ring

/-- The score coordinate at the origin vanishes: `q₀(0) = 0`.  Immediate from
homogeneity (`scoreHalfTangentCoordinate_norm_smul` at `c = 0`). -/
theorem scoreHalfTangentCoordinate_zero {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {p : ℕ} {U : Set (E p)} (M : CentralL1DensityModel μ U) :
    M.scoreHalfTangentCoordinate (0 : E p) = 0 := by
  have h : ‖M.scoreHalfTangentCoordinate (0 : E p)‖ = 0 := by
    simpa using M.scoreHalfTangentCoordinate_norm_smul (0 : ℝ) (0 : E p)
  exact norm_eq_zero.mp h

/-- The manuscript's `C₀ = sup_{q₀(h) ≤ 1} ‖h‖₂`: the size in `E p` of the unit
score ball.  It is finite exactly when the score profile `q₀` dominates the
Euclidean norm, i.e. when `q₀` is a norm rather than a proper seminorm. -/
def scoreWindowRadius {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ}
    {U : Set (E p)} (M : CentralL1DensityModel μ U) : ℝ :=
  sSup ((fun u : E p => ‖u‖) '' {u : E p | ‖M.scoreHalfTangentCoordinate u‖ ≤ 1})

/-- `C₀ ≥ 0`: the origin lies in the unit score ball. -/
theorem scoreWindowRadius_nonneg {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℕ} {U : Set (E p)} (M : CentralL1DensityModel μ U)
    (hBdd : BddAbove ((fun u : E p => ‖u‖)
      '' {u : E p | ‖M.scoreHalfTangentCoordinate u‖ ≤ 1})) :
    0 ≤ M.scoreWindowRadius := by
  have hmem : (0 : E p) ∈ {u : E p | ‖M.scoreHalfTangentCoordinate u‖ ≤ 1} := by
    rw [Set.mem_ofPred_eq, M.scoreHalfTangentCoordinate_zero]
    norm_num
  have h := le_csSup hBdd ⟨(0 : E p), hmem, rfl⟩
  simpa only [scoreWindowRadius, norm_zero] using h

/-- **Boundedness of the unit score ball forces `q₀` to be a norm.**  If
`q₀(u) = 0` with `u ≠ 0`, homogeneity gives `q₀(c • u) = 0 ≤ 1` for every `c`,
so the unit score ball contains the whole line `ℝ • u`, which cannot be
bounded.  Consequently the manuscript's `C₀ < ∞` already entails that no
direction of `E p` is invisible to the score profile; injectivity is *derived*,
not assumed. -/
theorem scoreHalfTangentCoordinate_eq_zero_of_norm_eq_zero {X : Type*}
    [MeasurableSpace X] {μ : Measure X} {p : ℕ} {U : Set (E p)}
    (M : CentralL1DensityModel μ U)
    (hBdd : BddAbove ((fun u : E p => ‖u‖)
      '' {u : E p | ‖M.scoreHalfTangentCoordinate u‖ ≤ 1}))
    {u : E p} (hu : ‖M.scoreHalfTangentCoordinate u‖ = 0) : u = 0 := by
  by_contra hne
  have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hne
  obtain ⟨C, hC⟩ := hBdd
  have hC0 : 0 ≤ C := by
    have h := hC ⟨(0 : E p), by
      rw [Set.mem_ofPred_eq, M.scoreHalfTangentCoordinate_zero]
      norm_num, rfl⟩
    simpa using h
  have hbound : ∀ c : ℝ, |c| * ‖u‖ ≤ C := by
    intro c
    have hmem : c • u ∈ {v : E p | ‖M.scoreHalfTangentCoordinate v‖ ≤ 1} := by
      rw [Set.mem_ofPred_eq, M.scoreHalfTangentCoordinate_norm_smul, hu, mul_zero]
      norm_num
    have h := hC ⟨c • u, hmem, rfl⟩
    change ‖c • u‖ ≤ C at h
    rwa [norm_smul, Real.norm_eq_abs] at h
  have hc : 0 < (C + 1) / ‖u‖ := div_pos (by linarith) hpos
  have h1 := hbound ((C + 1) / ‖u‖)
  rw [abs_of_pos hc, div_mul_cancel₀ (C + 1) (ne_of_gt hpos)] at h1
  linarith

/-- **`C₀` dominates the Euclidean norm through `q₀`.**  The single hypothesis is
the manuscript's `C₀ < ∞`, i.e. that the unit score ball is bounded in `E p`;
injectivity of `q₀` is deduced from it
(`scoreHalfTangentCoordinate_eq_zero_of_norm_eq_zero`).  This is the domination
`‖h‖ ≤ C₀ · q₀(h)` that makes the score ball a subset of the Euclidean ball. -/
theorem norm_le_scoreWindowRadius_mul {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {p : ℕ} {U : Set (E p)} (M : CentralL1DensityModel μ U)
    (hBdd : BddAbove ((fun u : E p => ‖u‖)
      '' {u : E p | ‖M.scoreHalfTangentCoordinate u‖ ≤ 1}))
    (u : E p) :
    ‖u‖ ≤ M.scoreWindowRadius * ‖M.scoreHalfTangentCoordinate u‖ := by
  by_cases hq : ‖M.scoreHalfTangentCoordinate u‖ = 0
  · rw [hq, mul_zero]
    exact le_of_eq (by
      rw [M.scoreHalfTangentCoordinate_eq_zero_of_norm_eq_zero hBdd hq, norm_zero])
  · have hqpos : 0 < ‖M.scoreHalfTangentCoordinate u‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm hq)
    have hmem : (‖M.scoreHalfTangentCoordinate u‖)⁻¹ • u
        ∈ {v : E p | ‖M.scoreHalfTangentCoordinate v‖ ≤ 1} := by
      have h1 : ‖M.scoreHalfTangentCoordinate ((‖M.scoreHalfTangentCoordinate u‖)⁻¹ • u)‖
          = 1 := by
        rw [M.scoreHalfTangentCoordinate_norm_smul, abs_of_pos (inv_pos.mpr hqpos),
          inv_mul_cancel₀ hq]
      exact h1.le
    have hle : ‖(‖M.scoreHalfTangentCoordinate u‖)⁻¹ • u‖ ≤ M.scoreWindowRadius := by
      have h := le_csSup hBdd
        ⟨(‖M.scoreHalfTangentCoordinate u‖)⁻¹ • u, hmem, rfl⟩
      simpa only [scoreWindowRadius] using h
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hqpos)] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hqpos)
    have hleft : ‖M.scoreHalfTangentCoordinate u‖ *
        ((‖M.scoreHalfTangentCoordinate u‖)⁻¹ * ‖u‖) = ‖u‖ := by
      rw [← mul_assoc, mul_inv_cancel₀ hq, one_mul]
    have hright : ‖M.scoreHalfTangentCoordinate u‖ * M.scoreWindowRadius =
        M.scoreWindowRadius * ‖M.scoreHalfTangentCoordinate u‖ := mul_comm _ _
    rwa [hleft, hright] at hmul

/-- **The window inclusion.**  The score ball of radius `R` is contained in the
Euclidean ball of radius `C₀ · R`.  No sign condition on `R` is needed: the
domination `‖u‖ ≤ C₀ q₀(u)` and `q₀(u) ≤ R` give `‖u‖ ≤ C₀ R` by monotonicity
of multiplication by the nonnegative `C₀`; when `R < 0` both conclusions are
vacuous because the score ball is then empty. -/
theorem scoreBall_subset_euclideanBall {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {p : ℕ} {U : Set (E p)} (M : CentralL1DensityModel μ U)
    (hBdd : BddAbove ((fun u : E p => ‖u‖)
      '' {u : E p | ‖M.scoreHalfTangentCoordinate u‖ ≤ 1})) (R : ℝ) :
    {u : E p | ‖M.scoreHalfTangentCoordinate u‖ ≤ R}
      ⊆ {u : E p | ‖u‖ ≤ M.scoreWindowRadius * R} :=
  fun u hu => (M.norm_le_scoreWindowRadius_mul hBdd u).trans
    (mul_le_mul_of_nonneg_left hu (M.scoreWindowRadius_nonneg hBdd))

/-- **The transfer from the Euclidean window to the score window.**  A `limsup`
bound for a window display `F` taken over the Euclidean ball of radius
`C₀ R n` implies the same bound over the manuscript's score ball of radius
`R n`, where `C₀ = scoreWindowRadius` is read off the single hypothesis
`hBdd` (`C₀ < ∞`) through `scoreBall_subset_euclideanBall`. -/
theorem limsup_scoreWindow_le_of_euclideanWindow {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {p : ℕ} {U : Set (E p)} (M : CentralL1DensityModel μ U)
    (hBdd : BddAbove ((fun u : E p => ‖u‖)
      '' {u : E p | ‖M.scoreHalfTangentCoordinate u‖ ≤ 1}))
    {R : ℕ → ℝ} {F : ℕ → E p → ℝ≥0∞} {a : ℝ≥0∞}
    (h : limsup (fun n => ⨆ u ∈ {u : E p | ‖u‖ ≤ M.scoreWindowRadius * R n}, F n u)
      atTop ≤ a) :
    limsup (fun n => ⨆ u ∈ {u : E p | ‖M.scoreHalfTangentCoordinate u‖ ≤ R n},
      F n u) atTop ≤ a :=
  (limsup_windowSup_le_of_subset (F := F)
    (T := fun n => {u : E p | ‖M.scoreHalfTangentCoordinate u‖ ≤ R n})
    (T' := fun n => {u : E p | ‖u‖ ≤ M.scoreWindowRadius * R n})
    (fun n => M.scoreBall_subset_euclideanBall hBdd (R n))).trans h

/-- **`thm:privacy-regime-efficiency` / `eq:privacy-regime-efficiency`.**

Under the privacy-dominated regime (`eq:privacy-dominated-regime`, encoded in
`hτ`/`hκ`/`hκ0`/`hκ1`) there is a sufficiently slowly diverging radius sequence
`R n → ∞` with `R n / τ n → 0` such that, with the local neighborhoods
`Θ n = scoreHalfTangentWindow R τ n` of `eq:privacy-local-parameter-set`
(automatically contained in the parameter set `U`, i.e. `Θ n ⊂ Θ`),

  `lim_n τ n ^ 2 * inf_{ψ̂ n : (ε n, δ n)-DP} sup_{θ ∈ Θ n} E_θ ‖ψ̂ n - ψ θ‖²_W = 𝔠(W)`,

expressed as `Tendsto f atTop (𝓝 (ambientProfileConstant κ A J W))` with
`f n = τ n ^ 2 * approxDPMinimaxRisk ... (Θ n)` and
`A = M₀.scoreHalfTangentCoordinate`, `τ n = dpTau n (ε n) (δ n)`.

The lower bound is discharged by
`ambientProfileConstant_le_privacy_q0_minimax_liminf`; the upper side is `hup`,
whose shape is the manuscript's attaining-estimator bound, stated for the
*actual* estimator risk `sup_{θ ∈ Θ n} E_θ ‖ψ̂ n - ψ θ‖²_W`.  The companion
`privacyRegime_efficiency_tendsto_of_euclideanWindowDisplay` *derives* `hup`
from the window bound together with the two law-level inputs `hMdp`
and `hidLaw`; this version keeps `hup` as a hypothesis so that the
order-theoretic assembly is available on its own.  See the module docstring.

The slow-radius hypotheses `R n → ∞` (`hR`) and `R n / τ n → 0` (`hslow`) are
carried for fidelity with
`eq:privacy-local-parameter-set`/`thm:privacy-regime-efficiency`.  The slowness
is what makes `hup` available in the first place (it is a hypothesis of the
attainment theorem). The assembly itself does not use `hslow`. -/

theorem privacyRegime_efficiency_tendsto
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {p d : ℕ} {μ : Measure X} {U : Set (E p)}
    (M₀ : CentralL1DensityModel μ U)
    [MeasurableSpace (TangentL1 M₀.centerLaw)]
    [BorelSpace (TangentL1 M₀.centerLaw)]
    (ψ : E p → E d) (J : E p →L[ℝ] E d)
    (hψ : HasFDerivAt ψ J M₀.center)
    (W : E d →L[ℝ] E d) (hW : PositiveDefinite W)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    {κ : ℝ}
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hκ : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hslow : Tendsto (fun n => R n / dpTau n (ε n) (δ n)) atTop (𝓝 0))
    (hup : ∀ ξ : ℝ, 0 < ξ → ∃ M : ∀ n, EstimatorKernel X n d,
      (∀ n, IsApproxDP (M n) (ε n) (δ n)) ∧
      limsup (fun n => ENNReal.ofReal ((dpTau n (ε n) (δ n)) ^ 2) *
        worstCaseQuadraticRisk M₀.modelLaw (fun θ : U => ψ θ.val) (M n) W
          (M₀.scoreHalfTangentWindow R (fun n => dpTau n (ε n) (δ n)) n)) atTop
        ≤ ambientProfileConstant κ (V := TangentL1 M₀.centerLaw)
              M₀.scoreHalfTangentCoordinate (fun h => J h) W + ENNReal.ofReal ξ) :
    Tendsto (fun n => ENNReal.ofReal ((dpTau n (ε n) (δ n)) ^ 2) *
        approxDPMinimaxRisk M₀.modelLaw (fun θ : U => ψ θ.val) n (ε n) (δ n) W
          (M₀.scoreHalfTangentWindow R (fun n => dpTau n (ε n) (δ n)) n)) atTop
      (𝓝 (ambientProfileConstant κ (V := TangentL1 M₀.centerLaw)
            M₀.scoreHalfTangentCoordinate (fun h => J h) W)) := by
  let τ : ℕ → ℝ := fun n => dpTau n (ε n) (δ n)
  let T : ℕ → Set U := fun n => M₀.scoreHalfTangentWindow R τ n
  let a : ℝ≥0∞ := ambientProfileConstant κ (V := TangentL1 M₀.centerLaw)
    M₀.scoreHalfTangentCoordinate (fun h => J h) W
  let f : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal ((τ n) ^ 2) *
    approxDPMinimaxRisk M₀.modelLaw (fun θ : U => ψ θ.val) n (ε n) (δ n) W (T n)
  suffices h : Tendsto f atTop (𝓝 a) by simpa only [f, a, τ, T] using h
  have hlow : a ≤ liminf f atTop :=
    M₀.ambientProfileConstant_le_privacy_q0_minimax_liminf
      ψ J hψ W hW ε δ hε hδ R hR hτ hκ hκ0 hκ1
  refine tendsto_of_le_liminf_of_forall_exists_limsup_le hlow fun ξ hξ => ?_
  obtain ⟨M, hM, hlim⟩ := hup ξ hξ
  refine ⟨fun n => ENNReal.ofReal ((τ n) ^ 2) *
      worstCaseQuadraticRisk M₀.modelLaw (fun θ : U => ψ θ.val) (M n) W (T n),
    fun n => mul_le_mul_right
      (approxDPMinimaxRisk_le M₀.modelLaw (fun θ : U => ψ θ.val) (M n) (hM n) W
        (T n)) _, ?_⟩
  simpa only [a, τ, T] using hlim

/-- **`eq:privacy-regime-efficiency` from a Euclidean-window bound.**

This is `privacyRegime_efficiency_tendsto` with its abstract upper-bound
hypothesis `hup` replaced by the three *law-level* inputs that the
attainment theorem
(`exists_kernel_estimatorRisk_limsup_le_ambientProfileConstant`) actually
provides, together with the output-law identification of the estimator:

* `hMdp` — the estimator sequence is `(ε n, δ n)`-DP.  This is the only
  remaining privacy input: `EstimatorKernel X n d` is by definition
  `Mechanism X (E d) n`, and a mechanism with a measurable readout enters the
  class with the same budget and the same risk by
  `exists_approxDP_estimatorKernel_representation` /
  `mechanismRisk_postprocess`; what is *not* available off the shelf is the
  data-dependent mechanism itself (histogram query, release, readout), because
  the attainment theorem is stated at the level of output laws and a *single*
  kernel must realize a different output law at every parameter, so it cannot
  be recovered from a per-parameter law assignment.  `hMdp` is therefore
  supplied rather than derived.
* `hidLaw` — the estimator output law at the parameter
  `θ u = θ₀ + τ n⁻¹ • u` is the release law `ν n u` pushed forward by the
  readout `z ↦ ψ θ₀ + τ n⁻¹ • z`.  This is the manuscript's
  `ψ̂ n = ψ(θ₀) + Ū_{n,m_n,R_n}/τ n` read backwards, and it is the identification
  that turns the assembly's *scaled* loss into `τ n ^ 2` times the unscaled
  risk (`ofReal_sq_mul_worstCaseQuadraticRisk_le_windowSup`).
* `hlandedEuclid` — the `limsup` bound on the window risk, with
  the sup taken over the **Euclidean** ball `{u | ‖u‖ ≤ C₀ R n}`.  This is the
  window on which the corollary
  `windowRisk_limsup_le_of_euclideanWindow` is stated.
  The bound on the manuscript’s *score* ball
  `{u | ‖scoreHalfTangentCoordinate u‖ ≤ R n}` is then *derived* by
  `limsup_scoreWindow_le_of_euclideanWindow` from the inclusion
  `scoreBall_subset_euclideanBall` (the score ball is a subset of the Euclidean
  ball of radius `C₀ R n`, never a superset).  In particular `hlandedEuclid`
  uses the same window and expresses the risk bound in terms of
  `ν n u` (release law), `D n u` (readout) and
  `M n` (postprocessed mechanism), i.e. the same instantiation as `hMdp` and
  `hidLaw`.

The constant `C₀` is the manuscript's `sup_{q₀(h) ≤ 1} ‖h‖₂`, here the `def`
`scoreWindowRadius`.  Its finiteness is the single hypothesis `hC₀finite`
(`BddAbove` of the unit score ball); from it
`scoreHalfTangentCoordinate_eq_zero_of_norm_eq_zero` deduces that `q₀` is
injective, `scoreWindowRadius_nonneg` that `C₀ ≥ 0`, and
`norm_le_scoreWindowRadius_mul` the domination `‖u‖ ≤ C₀ · q₀(u)`.  Nothing
about the window is assumed beyond `C₀ < ∞`.

The abstract risk limsup of `privacyRegime_efficiency_tendsto`'s `hup` is then
*derived*: `approxDPMinimaxRisk_le` pushes the minimax infimum below the risk
of `M n`, and `hidLaw` plus the two algebraic identities identifies that risk
with the display. -/
theorem privacyRegime_efficiency_tendsto_of_euclideanWindowDisplay
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {p d : ℕ} {μ : Measure X} {U : Set (E p)}
    (M₀ : CentralL1DensityModel μ U)
    [MeasurableSpace (TangentL1 M₀.centerLaw)]
    [BorelSpace (TangentL1 M₀.centerLaw)]
    (ψ : E p → E d) (J : E p →L[ℝ] E d)
    (hψ : HasFDerivAt ψ J M₀.center)
    (W : E d →L[ℝ] E d) (hW : PositiveDefinite W)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    {κ : ℝ}
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hκ : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hslow : Tendsto (fun n => R n / dpTau n (ε n) (δ n)) atTop (𝓝 0))
    (hC₀finite : BddAbove ((fun u : E p => ‖u‖)
      '' {u : E p | ‖M₀.scoreHalfTangentCoordinate u‖ ≤ 1}))
    (ν : ℕ → E p → Measure (E d))
    (D : ℕ → E p → E d → E d) (hD : ∀ n u, Measurable (D n u))
    (M : ∀ n : ℕ, EstimatorKernel X n d)
    (hMdp : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (hidLaw : ∀ (n : ℕ) (u : E p) (hu : ‖M₀.scoreHalfTangentCoordinate u‖ ≤ R n)
        (hmem : M₀.center + (dpTau n (ε n) (δ n))⁻¹ • u ∈ U),
      iidOutputLaw (M n) (M₀.modelLaw ⟨M₀.center + (dpTau n (ε n) (δ n))⁻¹ • u, hmem⟩)
        = (ν n u).map (fun ω => ψ M₀.center + (dpTau n (ε n) (δ n))⁻¹ • D n u ω))
    (hlandedEuclid : ∀ ξ : ℝ, 0 < ξ →
      limsup (fun n => ⨆ u ∈ {u : E p | ‖u‖ ≤ M₀.scoreWindowRadius * R n},
        ∫⁻ ω, quadraticLoss W
          ((dpTau n (ε n) (δ n)) • ψ (M₀.center + (dpTau n (ε n) (δ n))⁻¹ • u))
          ((dpTau n (ε n) (δ n)) • ψ M₀.center + D n u ω) ∂(ν n u)) atTop
        ≤ ambientProfileConstant κ (V := TangentL1 M₀.centerLaw)
              M₀.scoreHalfTangentCoordinate (fun h => J h) W + ENNReal.ofReal ξ) :
    Tendsto (fun n => ENNReal.ofReal ((dpTau n (ε n) (δ n)) ^ 2) *
        approxDPMinimaxRisk M₀.modelLaw (fun θ : U => ψ θ.val) n (ε n) (δ n) W
          (M₀.scoreHalfTangentWindow R (fun n => dpTau n (ε n) (δ n)) n)) atTop
      (𝓝 (ambientProfileConstant κ (V := TangentL1 M₀.centerLaw)
            M₀.scoreHalfTangentCoordinate (fun h => J h) W)) := by
  let τ : ℕ → ℝ := fun n => dpTau n (ε n) (δ n)
  let T : ℕ → Set U := fun n => M₀.scoreHalfTangentWindow R τ n
  let a : ℝ≥0∞ := ambientProfileConstant κ (V := TangentL1 M₀.centerLaw)
    M₀.scoreHalfTangentCoordinate (fun h => J h) W
  let f : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal ((τ n) ^ 2) *
    approxDPMinimaxRisk M₀.modelLaw (fun θ : U => ψ θ.val) n (ε n) (δ n) W (T n)
  suffices h : Tendsto f atTop (𝓝 a) by simpa only [f, a, τ, T] using h
  have hlow : a ≤ liminf f atTop :=
    M₀.ambientProfileConstant_le_privacy_q0_minimax_liminf
      ψ J hψ W hW ε δ hε hδ R hR hτ hκ hκ0 hκ1
  have hPSD : PositiveSemidefinite W := positiveSemidefinite_of_positiveDefinite hW
  have hτne : ∀ᶠ n in atTop, τ n ≠ 0 :=
    hτ.eventually (eventually_ge_atTop 1) |>.mono fun n hn => by
      simp only [τ]
      linarith
  -- The bound holds on the Euclidean window `‖u‖ ≤ C₀ R n`.
  -- the manuscript's score window is the smaller set `q₀(u) ≤ R n`.
  have hlanded : ∀ ξ : ℝ, 0 < ξ →
      limsup (fun n => ⨆ u ∈ {u : E p | ‖M₀.scoreHalfTangentCoordinate u‖ ≤ R n},
        ∫⁻ ω, quadraticLoss W
          ((dpTau n (ε n) (δ n)) • ψ (M₀.center + (dpTau n (ε n) (δ n))⁻¹ • u))
          ((dpTau n (ε n) (δ n)) • ψ M₀.center + D n u ω) ∂(ν n u)) atTop
        ≤ ambientProfileConstant κ (V := TangentL1 M₀.centerLaw)
              M₀.scoreHalfTangentCoordinate (fun h => J h) W + ENNReal.ofReal ξ :=
    fun ξ hξ =>
      M₀.limsup_scoreWindow_le_of_euclideanWindow hC₀finite (hlandedEuclid ξ hξ)
  refine tendsto_of_le_liminf_of_limsup_le_ofReal_add hlow fun ξ hξ => ?_
  refine (limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)).trans
    (hlanded ξ hξ)
  filter_upwards [hτne] with n hn
  have hdisp : ENNReal.ofReal ((dpTau n (ε n) (δ n)) ^ 2) *
      worstCaseQuadraticRisk M₀.modelLaw (fun θ : U => ψ θ.val) (M n) W
        (M₀.scoreHalfTangentWindow R (fun n => dpTau n (ε n) (δ n)) n)
      ≤ ⨆ u ∈ {u : E p | ‖M₀.scoreHalfTangentCoordinate u‖ ≤ R n},
        ∫⁻ ω, quadraticLoss W
            ((dpTau n (ε n) (δ n)) • ψ (M₀.center + (dpTau n (ε n) (δ n))⁻¹ • u))
            ((dpTau n (ε n) (δ n)) • ψ M₀.center + D n u ω) ∂(ν n u) :=
    M₀.ofReal_sq_mul_worstCaseQuadraticRisk_le_windowSup ψ W hPSD (M n) (ν n) (D n)
      (hD n) (dpTau n (ε n) (δ n)) (R n) hn (fun u hu hmem => hidLaw n u hu hmem)
  refine (mul_le_mul_right (approxDPMinimaxRisk_le M₀.modelLaw (fun θ : U => ψ θ.val)
    (M n) (hMdp n) W (T n)) _).trans ?_
  simpa only [T, τ, Set.mem_ofPred_eq] using hdisp

end CentralL1DensityModel

namespace C1DensityScoreModel

-- As for `CentralL1DensityModel` above: the hypothesis `hu` records the score
-- window membership for readability and is not consumed by the statement.
set_option linter.unusedVariables false

/-- **`eq:privacy-regime-efficiency` for an open-domain `C¹` density-and-score
model.**  The central `L¹` interface that the lower bound and the assembly are
stated on is obtained from `C1DensityScoreModel` by
`C1DensityScoreModel.toCentralL1` (`Statistics/DensityModels/CentralL1FromC1`):
it keeps the same density map and the centred `L²` score at `θ₀`, uses the
Fréchet derivative `fderiv ℝ densityMap θ₀` as the `L¹` derivative, and derives
the Fréchet remainder from `ContDiffOn` at the interior point `θ₀`.  With
`M₀ := M.toCentralL1 θ₀` the equality is exactly the theorem of the central
interface, so this corollary is a pure change of model interface: in particular
no DQM or neighbourhood regularity is introduced.

The parameter `θ₀` is the manuscript's `θ₀`; `M.centerLaw θ₀` is the reference
law of the bridge, and `M.score θ₀` its score. -/
theorem privacyRegime_efficiency_tendsto_of_C1
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {p d : ℕ} {μ : Measure X} {U : Set (E p)}
    (M : C1DensityScoreModel μ U) (θ₀ : U)
    [MeasurableSpace (TangentL1 (M.toCentralL1 θ₀).centerLaw)]
    [BorelSpace (TangentL1 (M.toCentralL1 θ₀).centerLaw)]
    (ψ : E p → E d) (J : E p →L[ℝ] E d)
    (hψ : HasFDerivAt ψ J (M.toCentralL1 θ₀).center)
    (W : E d →L[ℝ] E d) (hW : PositiveDefinite W)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    {κ : ℝ}
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hκ : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hslow : Tendsto (fun n => R n / dpTau n (ε n) (δ n)) atTop (𝓝 0))
    (hC₀finite : BddAbove ((fun u : E p => ‖u‖)
      '' {u : E p | ‖(M.toCentralL1 θ₀).scoreHalfTangentCoordinate u‖ ≤ 1}))
    (ν : ℕ → E p → Measure (E d))
    (D : ℕ → E p → E d → E d) (hD : ∀ n u, Measurable (D n u))
    (Mk : ∀ n : ℕ, EstimatorKernel X n d)
    (hMdp : ∀ n, IsApproxDP (Mk n) (ε n) (δ n))
    (hidLaw : ∀ (n : ℕ) (u : E p)
        (hu : ‖(M.toCentralL1 θ₀).scoreHalfTangentCoordinate u‖ ≤ R n)
        (hmem : (M.toCentralL1 θ₀).center + (dpTau n (ε n) (δ n))⁻¹ • u ∈ U),
      iidOutputLaw (Mk n) ((M.toCentralL1 θ₀).modelLaw
          ⟨(M.toCentralL1 θ₀).center + (dpTau n (ε n) (δ n))⁻¹ • u, hmem⟩)
        = (ν n u).map (fun ω => ψ (M.toCentralL1 θ₀).center +
            (dpTau n (ε n) (δ n))⁻¹ • D n u ω))
    (hlandedEuclid : ∀ ξ : ℝ, 0 < ξ →
      limsup (fun n => ⨆ u ∈ {u : E p |
          ‖u‖ ≤ (M.toCentralL1 θ₀).scoreWindowRadius * R n},
        ∫⁻ ω, quadraticLoss W
          ((dpTau n (ε n) (δ n)) • ψ ((M.toCentralL1 θ₀).center +
            (dpTau n (ε n) (δ n))⁻¹ • u))
          ((dpTau n (ε n) (δ n)) • ψ (M.toCentralL1 θ₀).center + D n u ω) ∂(ν n u)) atTop
        ≤ ambientProfileConstant κ (V := TangentL1 (M.toCentralL1 θ₀).centerLaw)
              (M.toCentralL1 θ₀).scoreHalfTangentCoordinate (fun h => J h) W
            + ENNReal.ofReal ξ) :
    Tendsto (fun n => ENNReal.ofReal ((dpTau n (ε n) (δ n)) ^ 2) *
        approxDPMinimaxRisk (M.toCentralL1 θ₀).modelLaw (fun θ : U => ψ θ.val)
          n (ε n) (δ n) W
          ((M.toCentralL1 θ₀).scoreHalfTangentWindow R (fun n => dpTau n (ε n) (δ n)) n)) atTop
      (𝓝 (ambientProfileConstant κ (V := TangentL1 (M.toCentralL1 θ₀).centerLaw)
            (M.toCentralL1 θ₀).scoreHalfTangentCoordinate (fun h => J h) W)) :=
  (M.toCentralL1 θ₀).privacyRegime_efficiency_tendsto_of_euclideanWindowDisplay
    ψ J hψ W hW ε δ hε hδ R hR hτ hκ hκ0 hκ1 hslow hC₀finite ν D hD Mk hMdp
    hidLaw hlandedEuclid

end C1DensityScoreModel

namespace CentralL1DensityModel

/-- Actual privacy-regime efficiency and attainment under the original central
L¹ assumptions. The count construction chooses one estimator and one slow
score window; no mechanism, output limit, or risk certificate is supplied. -/
theorem exists_privacyRegime_efficiency_attaining_sequence
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {p d : ℕ} {μ : Measure X} {U : Set (E p)}
    (M₀ : CentralL1DensityModel μ U)
    (hident : Function.Injective (dpAmbientScoreMap M₀.centerLaw M₀.score
      (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered))
    (ψ : E p → E d) (J : E p →L[ℝ] E d) (hψ : HasFDerivAt ψ J M₀.center)
    (W : E d →L[ℝ] E d) (hW : PositiveDefinite W)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 0))
    {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hκ : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ)) :
    ∃ (R : ℕ → ℝ) (M : ∀ n, EstimatorKernel X n d),
      (∀ n, 0 ≤ R n) ∧ Tendsto R atTop atTop ∧
      Tendsto (fun n => R n / dpTau n (ε n) (δ n)) atTop (𝓝 0) ∧
      (∀ n, IsApproxDP (M n) (ε n) (δ n)) ∧
      (∀ n, (fun h => M₀.center + (dpTau n (ε n) (δ n))⁻¹ • h) ''
        {h | ‖M₀.scoreHalfTangentCoordinate h‖ ≤ R n} ⊆ U) ∧
      Tendsto (fun n => ENNReal.ofReal ((dpTau n (ε n) (δ n)) ^ 2) *
        worstCaseQuadraticRisk M₀.modelLaw (fun θ : U => ψ θ.val) (M n) W
          (M₀.scoreHalfTangentWindow R (fun n => dpTau n (ε n) (δ n)) n)) atTop
        (𝓝 (ambientProfileConstant κ M₀.scoreHalfTangentCoordinate J W)) ∧
      Tendsto (fun n => ENNReal.ofReal ((dpTau n (ε n) (δ n)) ^ 2) *
        approxDPMinimaxRisk M₀.modelLaw (fun θ : U => ψ θ.val) n (ε n) (δ n) W
          (M₀.scoreHalfTangentWindow R (fun n => dpTau n (ε n) (δ n)) n)) atTop
        (𝓝 (ambientProfileConstant κ M₀.scoreHalfTangentCoordinate J W)) := by
  classical
  let A := dpAmbientScoreMap M₀.centerLaw M₀.score
    (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered
  have hA (h : E p) : A h = M₀.scoreHalfTangentCoordinate h := rfl
  have hWpsd : PositiveSemidefinite W := by
    refine ⟨hW.1, fun x => ?_⟩
    by_cases hx : x = 0
    · simp [hx]
    · exact (hW.2 x hx).le
  obtain ⟨par, hp, _href, K, ρ, hρ, k, _hmono, hk, hσ, hU, hDP, hup⟩ :=
    M₀.exists_canonicalProjective_expanding_attainment hident hκ0 hκ1
      ε δ hε hδ hτ 0 hlam hκ W hWpsd ψ J hψ
  let τ := fun n => dpTau n (ε n) (δ n)
  let σ := fun n => Real.sqrt (dpSigmaSq n (ε n) (δ n))
  let r := fun n => (k n : ℝ) + 1
  let R := fun n => r n * (τ n * σ n)
  let q₀ := fun j => M₀.partitionParameter (par j).f (par j).measurable_f (hp j) M₀.center
  let M : ∀ n, EstimatorKernel X n d := fun n =>
    countChannelModelEstimator (n := n) (K (k n)) (q₀ (k n))
      (par (k n)).f (par (k n)).measurable_f (dpCalibratedEta κ (ε n) (δ n))
      W 0 (ρ (k n)) (ψ M₀.center) (σ n)
  have hM (n : ℕ) : IsApproxDP (M n) (ε n) (δ n) := hDP n
  have hτnn (n : ℕ) : 0 ≤ τ n := dpTau_nonneg n (hε n) (hδ n)
  have hτpos : ∀ᶠ n in atTop, 0 < τ n := hτ.eventually_gt_atTop 0
  have hscale : Tendsto (fun n => τ n * σ n) atTop (𝓝 1) := by
    simpa only [zero_add, add_zero, Real.sqrt_one] using
      dpTau_mul_sqrt_dpSigmaSq_tendsto_of_lambda ε δ hε hδ hτ hlam
  have hscalePos : ∀ᶠ n in atTop, 0 < τ n * σ n := hscale.eventually (lt_mem_nhds zero_lt_one)
  have hr : Tendsto r atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hk).atTop_add tendsto_const_nhds
  have hR : Tendsto R atTop atTop := hr.atTop_mul_pos zero_lt_one hscale
  have hRnn (n : ℕ) : 0 ≤ R n := by
    dsimp [R, r]; exact mul_nonneg (by positivity) (mul_nonneg (hτnn n) (Real.sqrt_nonneg _))
  have hslow : Tendsto (fun n => R n / τ n) atTop (𝓝 0) := by
    apply hσ.congr'
    filter_upwards [hτpos] with n hn
    dsimp [R, r, τ, σ] at *
    field_simp
  have hset (n : ℕ) (ht : 0 < τ n) (hz : 0 < τ n * σ n) :
      (fun h => M₀.center + (τ n)⁻¹ • h) '' {h | ‖M₀.scoreHalfTangentCoordinate h‖ ≤ R n} =
      (fun h => M₀.center + σ n • h) '' {h | ‖A h‖ ≤ r n} := by
    have hsn : 0 < σ n := (mul_pos_iff_of_pos_left ht).mp hz
    ext θ
    constructor
    · rintro ⟨u, hu, rfl⟩
      change ‖M₀.scoreHalfTangentCoordinate u‖ ≤ R n at hu
      refine ⟨(τ n * σ n)⁻¹ • u, ?_, ?_⟩
      · rw [Set.mem_ofPred_eq, map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz.le), hA]
        change (τ n * σ n)⁻¹ * ‖M₀.scoreHalfTangentCoordinate u‖ ≤ r n
        exact (inv_mul_le_iff₀ hz).mpr (by simpa only [Set.mem_ofPred_eq, R, mul_comm] using hu)
      · dsimp only
        congr 1
        rw [smul_smul]
        congr 1
        field_simp [ht.ne', hsn.ne']
    · rintro ⟨u, hu, rfl⟩
      change ‖A u‖ ≤ r n at hu
      refine ⟨(τ n * σ n) • u, ?_, ?_⟩
      · change ‖A ((τ n * σ n) • u)‖ ≤ R n
        rw [map_smul, norm_smul, Real.norm_of_nonneg hz.le]
        simpa only [R, mul_comm] using mul_le_mul_of_nonneg_left hu hz.le
      · dsimp only
        congr 1
        rw [smul_smul]
        congr 1
        field_simp [ht.ne', hsn.ne']
  have hsets : ∀ᶠ n in atTop,
      M₀.scoreHalfTangentWindow R τ n =
        {θ : U | θ.val ∈ (fun h => M₀.center + σ n • h) '' {h | ‖A h‖ ≤ r n}} := by
    filter_upwards [hτpos, hscalePos] with n ht hz
    ext θ
    change (∃ u, ‖M₀.scoreHalfTangentCoordinate u‖ ≤ R n ∧ θ.val = M₀.center + (τ n)⁻¹ • u) ↔ _
    rw [← hset n ht hz]
    simp only [Set.mem_image, Set.mem_ofPred_eq, eq_comm]
  have hdomain : ∀ᶠ n in atTop, (fun h => M₀.center + (τ n)⁻¹ • h) ''
      {h | ‖M₀.scoreHalfTangentCoordinate h‖ ≤ R n} ⊆ U := by
    filter_upwards [hτpos, hscalePos, hU] with n ht hz hu
    rw [hset n ht hz]
    exact hu
  let risk := fun n => worstCaseQuadraticRisk M₀.modelLaw (fun θ : U => ψ θ.val) (M n) W
    (M₀.scoreHalfTangentWindow R τ n)
  let C := ambientProfileConstant κ M₀.scoreHalfTangentCoordinate J W
  have hcanonical : dpCanonicalProjectiveConstant M₀.centerLaw M₀.score
      (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered κ 0 A J W = C := by
    exact canonicalProjective_zero_eq_ambientProfileConstant M₀.centerLaw M₀.score
      (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered hident κ hκ0 hκ1 J W hW
  have huprisk : limsup (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) * risk n) atTop ≤ C := by
    rw [← hcanonical]
    refine le_trans (le_of_eq (Filter.limsup_congr ?_)) hup
    filter_upwards [hsets] with n hn
    simp only [risk, M, q₀, σ, hn, r, A]
  let a := fun n => ENNReal.ofReal (dpSigmaSq n (ε n) (δ n) * (τ n) ^ 2)
  have ha : Tendsto a atTop (𝓝 1) := by
    have ht := (continuous_snd.tendsto ((0 : ℝ), (1 : ℝ))).comp
      (dpBudget_zeroLambda_joint_scale_limit ε δ hε hδ
        (dpGamma_eventually_pos_of_dpTau_tendsto_atTop ε δ hε hδ hτ) hlam)
    simpa only [ENNReal.ofReal_one, Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
  have hmul := ENNReal.limsup_mul_le'
    (u := a) (v := fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) * risk n) (f := atTop)
    (Or.inl (by rw [ha.limsup_eq]; exact one_ne_zero))
    (Or.inl (by rw [ha.limsup_eq]; exact ENNReal.one_ne_top))
  rw [ha.limsup_eq, one_mul] at hmul
  have hnorm : (fun n => ENNReal.ofReal ((τ n)^2) * risk n) =ᶠ[atTop]
      (fun n => a n * (ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) * risk n)) := by
    filter_upwards [hscalePos] with n hn
    have hspos : 0 < dpSigmaSq n (ε n) (δ n) := by
      have hs : 0 < σ n := (mul_pos_iff.mp hn).elim (fun h => h.2) (fun h => False.elim ((not_lt_of_ge (hτnn n)) h.1))
      exact Real.sqrt_pos.mp hs
    rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg hspos.le (sq_nonneg _))]
    congr 2
    field_simp [hspos.ne']
  have hupτ : limsup (fun n => ENNReal.ofReal ((τ n)^2) * risk n) atTop ≤ C := by
    rw [Filter.limsup_congr hnorm]
    exact hmul.trans huprisk
  have hlow := M₀.ambientProfileConstant_le_privacy_q0_minimax_liminf
    ψ J hψ W hW ε δ hε hδ R hR hτ hκ hκ0 hκ1
  have hcompare (n : ℕ) : ENNReal.ofReal ((τ n)^2) *
      approxDPMinimaxRisk M₀.modelLaw (fun θ : U => ψ θ.val) n (ε n) (δ n) W
        (M₀.scoreHalfTangentWindow R τ n) ≤ ENNReal.ofReal ((τ n)^2) * risk n :=
    mul_le_mul_right (approxDPMinimaxRisk_le M₀.modelLaw (fun θ : U => ψ θ.val)
      (M n) (hM n) W _) _
  have hactual : Tendsto (fun n => ENNReal.ofReal ((τ n)^2) * risk n) atTop (𝓝 C) :=
    tendsto_of_le_liminf_of_limsup_le
      (hlow.trans (liminf_le_liminf (Eventually.of_forall hcompare) (by isBoundedDefault) (by isBoundedDefault)))
      hupτ (by isBoundedDefault) (by isBoundedDefault)
  have hminimax := tendsto_of_le_liminf_of_limsup_le hlow
    ((limsup_le_limsup (Eventually.of_forall hcompare) (by isBoundedDefault) (by isBoundedDefault)).trans hupτ)
    (by isBoundedDefault) (by isBoundedDefault)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hdomain
  let R' : ℕ → ℝ := fun n => if N ≤ n then R n else 0
  have heq : R' =ᶠ[atTop] R := by
    filter_upwards [eventually_ge_atTop N] with n hn
    simp only [R', ite_eq_left hn]
  have hRnn' (n : ℕ) : 0 ≤ R' n := by
    dsimp [R']
    split
    · exact hRnn n
    · exact le_refl _
  refine ⟨R', M, hRnn', hR.congr' heq.symm, ?_, hM, ?_, ?_, ?_⟩
  · apply hslow.congr'
    filter_upwards [heq] with n hn
    rw [hn]
  · intro n
    by_cases hn : N ≤ n
    · simpa only [R', ite_eq_left hn] using hN n hn
    · rintro θ ⟨u, hu, rfl⟩
      change ‖A u‖ ≤ R' n at hu
      simp only [R', ite_eq_right hn] at hu
      have hz : A u = 0 := norm_eq_zero.mp (le_antisymm hu (norm_nonneg _))
      have hu0 : u = 0 := hident (hz.trans A.map_zero.symm)
      simpa only [hu0, smul_zero, add_zero] using M₀.center_mem
  · apply hactual.congr'
    filter_upwards [heq] with n hn
    simp only [risk, scoreHalfTangentWindow, hn, τ]
  · apply hminimax.congr'
    filter_upwards [heq] with n hn
    simp only [scoreHalfTangentWindow, hn]


/-- The fixed-window characterization in the privacy-dominated regime under
center L¹ regularity. The supremum over finite q₀ radii follows the sample-size
liminf, and the infimum over all private estimators stays inside that liminf. -/
theorem privacyRegime_fixedWindow_minimax_characterization
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {p d : ℕ} {μ : Measure X} {U : Set (E p)}
    (M : CentralL1DensityModel μ U)
    (hident : Function.Injective (dpAmbientScoreMap M.centerLaw M.score
      (M.score_integrable.integrable (by norm_num)) M.score_centered))
    (ψ : E p → E d) (J : E p →L[ℝ] E d) (hψ : HasFDerivAt ψ J M.center)
    (W : E d →L[ℝ] E d) (hW : PositiveDefinite W)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 0))
    {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hκ : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ)) :
    (⨆ R : ℝ≥0, liminf (fun n => ENNReal.ofReal ((dpTau n (ε n) (δ n)) ^ 2) *
      approxDPMinimaxRisk M.modelLaw (fun θ : U => ψ θ.val) n (ε n) (δ n) W
        (M.scoreHalfTangentWindow (fun _ => R) (fun n => dpTau n (ε n) (δ n)) n))
      atTop) = ambientProfileConstant κ M.scoreHalfTangentCoordinate J W := by
  let τ := fun n => dpTau n (ε n) (δ n)
  let value := fun R n => ENNReal.ofReal ((τ n) ^ 2) *
    approxDPMinimaxRisk M.modelLaw (fun θ : U => ψ θ.val) n (ε n) (δ n) W
      (M.scoreHalfTangentWindow R τ n)
  change (⨆ R : ℝ≥0, liminf (value (fun _ => R)) atTop) = _
  apply le_antisymm
  · obtain ⟨S, _, _, hS, _, _, _, _, hmin⟩ :=
      M.exists_privacyRegime_efficiency_attaining_sequence
        hident ψ J hψ W hW ε δ hε hδ hτ hlam hκ0 hκ1 hκ
    apply iSup_le
    intro R
    have hmono : ∀ᶠ n in atTop, value (fun _ => R) n ≤ value S n := by
      filter_upwards [hS.eventually_ge_atTop (R : ℝ)] with n hn
      apply mul_le_mul_right
      apply approxDPMinimaxRisk_mono_set
      rintro θ ⟨h, hh, he⟩
      exact ⟨h, hh.trans hn, he⟩
    exact (liminf_le_liminf hmono (by isBoundedDefault) (by isBoundedDefault)).trans_eq
      hmin.liminf_eq
  · have hdiag : ambientProfileConstant κ M.scoreHalfTangentCoordinate J W ≤
        ⨆ j : ℕ, liminf (value (fun _ => (j : ℝ))) atTop := by
      apply le_iSup_liminf_of_diverging_diagonal_lower
      intro k hk
      exact M.ambientProfileConstant_le_privacy_q0_minimax_liminf
        ψ J hψ W hW ε δ hε hδ (fun n => (k n : ℝ))
        (tendsto_natCast_atTop_atTop.comp hk) hτ hκ hκ0 hκ1
    exact hdiag.trans (iSup_le fun j =>
      le_iSup (fun R : ℝ≥0 => liminf (value (fun _ => R)) atTop) (j : ℝ≥0))


private theorem weightedNorm_nonneg_smul_impl {d : ℕ} (W : E d →L[ℝ] E d)
    (hW : PositiveSemidefinite W) {c : ℝ} (hc : 0 ≤ c) (v : E d) :
    weightedNorm W (c • v) = c * weightedNorm W v := by
  obtain ⟨Q, rfl⟩ := positiveSemidefinite_exists_gram hW
  simp only [weightedNorm_gram, map_smul, norm_smul, Real.norm_of_nonneg hc]

private theorem uniform_histogram_error_limits
    {X Y : Type*} [MeasurableSpace X]
    (P : ∀ n, Y → Measure (Dataset X n))
    (hP : ∀ n u, IsProbabilityMeasure (P n u))
    (T : ℕ → Set Y) (hT : ∀ n, (T n).Nonempty)
    (D : ∀ n, Y → Dataset X n → ℝ) (hD : ∀ n u S, 0 ≤ D n u S)
    (r R x : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 1))
    (hx : Tendsto x atTop (𝓝 0))
    (hRx : Tendsto (fun n => R n ^ 2 * (Real.exp (x n) - 1)) atTop (𝓝 0))
    (herror : ∀ᶠ n in atTop, ∀ q : ℝ, 0 ≤ q → q ≤ 1 → ∀ u ∈ T n,
      (∫⁻ S, profileFactor q (r n * D n u S) ∂P n u ≤ ENNReal.ofReal (Real.exp (x n))) ∧
      (∫⁻ S, profileDefect q (r n * D n u S) ∂P n u ≤ ENNReal.ofReal (Real.exp (x n) - 1)))
    {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    Tendsto (fun n => ⨆ u ∈ T n, ∫⁻ S, ENNReal.ofReal (D n u S) ∂P n u)
      atTop (𝓝 0) ∧
    Tendsto (fun n => ⨆ u ∈ T n, ∫⁻ S, profileFactor κ (r n * D n u S) ∂P n u)
      atTop (𝓝 1) ∧
    Tendsto (fun n => ENNReal.ofReal (R n ^ 2) *
      ⨆ u ∈ T n, ∫⁻ S, profileDefect κ (r n * D n u S) ∂P n u)
      atTop (𝓝 0) := by
  have hrhalf : ∀ᶠ n in atTop, (1 / 2 : ℝ) ≤ r n :=
    hr.eventually (eventually_ge_nhds (by norm_num))
  have hexp := Real.continuous_exp.continuousAt.tendsto.comp hx
  have he1 : Tendsto (fun n => ENNReal.ofReal (Real.exp (x n))) atTop (𝓝 1) := by
    simpa using ENNReal.tendsto_ofReal hexp
  have he2 : Tendsto (fun n => ENNReal.ofReal (2 * (Real.exp (x n) - 1)))
      atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal ((hexp.sub_const 1).const_mul 2)
  have heR : Tendsto (fun n => ENNReal.ofReal (R n ^ 2) *
      ENNReal.ofReal (Real.exp (x n) - 1)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal hRx
  have hmean : ∀ᶠ n in atTop, (⨆ u ∈ T n, ∫⁻ S, ENNReal.ofReal (D n u S) ∂P n u) ≤
      ENNReal.ofReal (2 * (Real.exp (x n) - 1)) := by
    filter_upwards [herror, hrhalf] with n hn hrn
    refine iSup_le fun u => iSup_le fun hu => ?_
    calc
      _ ≤ ∫⁻ S, ENNReal.ofReal 2 * profileDefect 0 (r n * D n u S) ∂P n u := by
        apply lintegral_mono
        intro S
        change ENNReal.ofReal (D n u S) ≤ ENNReal.ofReal 2 * profileDefect 0 (r n * D n u S)
        rw [profileDefect_zero (d := r n * D n u S) (mul_nonneg (by linarith) (hD n u S)),
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        apply ENNReal.ofReal_le_ofReal
        nlinarith [hD n u S]
      _ = ENNReal.ofReal 2 * ∫⁻ S, profileDefect 0 (r n * D n u S) ∂P n u :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (Real.exp (x n) - 1) :=
        mul_le_mul_right (hn 0 le_rfl zero_le_one u hu).2 _
      _ = _ := (ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)).symm
  have hfactor : ∀ᶠ n in atTop,
      1 ≤ (⨆ u ∈ T n, ∫⁻ S, profileFactor κ (r n * D n u S) ∂P n u) ∧
      (⨆ u ∈ T n, ∫⁻ S, profileFactor κ (r n * D n u S) ∂P n u) ≤
        ENNReal.ofReal (Real.exp (x n)) := by
    filter_upwards [herror, hrhalf] with n hn hrn
    constructor
    · obtain ⟨u, hu⟩ := hT n
      letI := hP n u
      refine le_iSup_of_le u (le_iSup_of_le hu ?_)
      calc
        (1 : ℝ≥0∞) = ∫⁻ S : Dataset X n, (1 : ℝ≥0∞) ∂P n u := by simp
        _ ≤ _ := lintegral_mono fun S => by
          rw [profileFactor, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr
            (mul_nonneg hκ0 (mul_nonneg (by linarith) (hD n u S))))
    · exact iSup_le fun u => iSup_le fun hu => (hn κ hκ0 hκ1 u hu).1
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he2
    (Eventually.of_forall fun n => bot_le) hmean, ?_, ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he1
      (hfactor.mono fun _ h => h.1) (hfactor.mono fun _ h => h.2)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds heR
      (Eventually.of_forall fun n => bot_le) ?_
    filter_upwards [herror] with n hn
    exact mul_le_mul_right (iSup_le fun u => iSup_le fun hu => (hn κ hκ0 hκ1 u hu).2) _


set_option maxHeartbeats 2400000 in
/-- `eq:histogram-score-approximation` and `lem:ambient-kernel-implementation`:
one kernel-independent choice of positive partitions refining modulo the center
law and window gives uniform mean
error tending to zero, exponential factor tending to one, and the window-square
weighted defect tending to zero. The same actual estimator has original-budget
privacy, the exact zero-calibration convention, and the nonlinear target risk bound. -/
theorem exists_refining_histogram_implementation_with_errors
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {p ℓ : ℕ} {μ : Measure X} {U : Set (E p)}
    (M : CentralL1DensityModel μ U)
    (hident : Function.Injective (dpAmbientScoreMap M.centerLaw M.score
      (M.score_integrable.integrable (by norm_num)) M.score_centered))
    (ψ : E p → E ℓ) (J : E p →L[ℝ] E ℓ) (hψ : HasFDerivAt ψ J M.center)
    (W : E ℓ →L[ℝ] E ℓ) (hW : PositiveDefinite W)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 0))
    {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hκ : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ)) :
    ∃ (d : ℕ → ℕ) (f : ∀ j, X → Option (Fin (d j)))
      (hf : ∀ j, Measurable (f j)) (hp : ∀ j c, M.centerLaw (f j ⁻¹' {c}) ≠ 0)
      (m : ℕ → ℕ) (R : ℕ → ℝ),
      (∀ j k, j ≤ k → ∃ r : Option (Fin (d k)) → Option (Fin (d j)),
        f j =ᵐ[M.centerLaw] r ∘ f k) ∧
      let D := fun n (u : E p) (S : Dataset X n) => ambientNorm M.centerLaw (fun y =>
        histogramInput (f (m n)) (fun c => (M.centerLaw (f (m n) ⁻¹' {c})).toReal)
          (dpGamma (ε n) (δ n)) S y - ambientScoreDirection M.score u y)
      let P := fun n (u : E p) => iidLaw
        (M.modelProbability (M.center + (dpTau n (ε n) (δ n))⁻¹ • u) : Measure X) n
      Tendsto m atTop atTop ∧ (∀ n, 0 ≤ R n) ∧ Tendsto R atTop atTop ∧
      Tendsto (fun n => R n / dpTau n (ε n) (δ n)) atTop (𝓝 0) ∧
      (∀ n, (fun u => M.center + (dpTau n (ε n) (δ n))⁻¹ • u) ''
        {u | ‖M.scoreHalfTangentCoordinate u‖ ≤ R n} ⊆ U) ∧
      (Tendsto (fun n => ⨆ u ∈ {u | ‖M.scoreHalfTangentCoordinate u‖ ≤ R n},
        ∫⁻ S, ENNReal.ofReal (D n u S) ∂P n u) atTop (𝓝 0) ∧
      Tendsto (fun n => ⨆ u ∈ {u | ‖M.scoreHalfTangentCoordinate u‖ ≤ R n},
        ∫⁻ S, profileFactor κ (dpCalibrationRatio κ (ε n) (δ n) * D n u S) ∂P n u)
        atTop (𝓝 1) ∧
      Tendsto (fun n => ENNReal.ofReal (R n ^ 2) *
        ⨆ u ∈ {u | ‖M.scoreHalfTangentCoordinate u‖ ≤ R n},
          ∫⁻ S, profileDefect κ (dpCalibrationRatio κ (ε n) (δ n) * D n u S) ∂P n u)
        atTop (𝓝 0)) ∧
      ∀ K : ProfileKernel κ (TangentL1 M.centerLaw) (E ℓ),
        let Est := fun n => histogramProfileEstimator M.centerLaw
          (f (m n)) (hf (m n)) (hp (m n)) K (dpGamma (ε n) (δ n))
          (dpCalibrationRatio κ (ε n) (δ n)) W (ψ M.center) (dpTau n (ε n) (δ n))
          (readoutRadius J W {u | ‖M.scoreHalfTangentCoordinate u‖ ≤ 1} * R n) n
        (∀ n, IsApproxDP (Est n) (ε n) (δ n)) ∧
        (∀ n, dpCalibratedEta κ (ε n) (δ n) = 0 → ∀ S : Dataset X n,
          (Est n).kernel S = Measure.dirac (ψ M.center)) ∧
        limsup (fun n => ENNReal.ofReal ((dpTau n (ε n) (δ n)) ^ 2) *
          worstCaseQuadraticRisk M.modelLaw (fun θ : U => ψ θ.val) (Est n) W
            (M.scoreHalfTangentWindow R (fun n => dpTau n (ε n) (δ n)) n)) atTop ≤
          ambientScoreSliceRisk K M.scoreHalfTangentCoordinate J W := by
  classical
  let A := dpAmbientScoreMap M.centerLaw M.score
    (M.score_integrable.integrable (by norm_num)) M.score_centered
  let K₀ : Set (E p) := {u | ‖A u‖ ≤ 1}
  have hKcompact : IsCompact K₀ := dpAmbientScoreMap_isCompact_ball _ _ _ _ hident 1
  have hKnonempty : K₀.Nonempty := ⟨0, by simp [K₀]⟩
  have hBdd : BddAbove ((fun u : E p => ‖u‖) '' K₀) :=
    (hKcompact.image continuous_norm).bddAbove
  let C₀ := M.scoreWindowRadius
  have hC₀ : 0 ≤ C₀ := M.scoreWindowRadius_nonneg hBdd
  have hnorm (u : E p) : ‖u‖ ≤ C₀ * ambientWindowProfile M.centerLaw M.score u := by
    simpa only [scoreHalfTangentCoordinate_norm, ambientWindowProfile,
      ambientNorm, ambientScoreDirection, centerLaw, C₀] using M.norm_le_scoreWindowRadius_mul hBdd u
  have hreadout : BddAbove ((fun u : E p => weightedNorm W (J u)) '' K₀) :=
    (hKcompact.image ((weightedNorm_continuous W).comp J.continuous)).bddAbove
  have hWpsd := positiveSemidefinite_of_positiveDefinite hW
  let γ := fun n => dpGamma (ε n) (δ n)
  let τ := fun n => dpTau n (ε n) (δ n)
  let r := fun n => dpCalibrationRatio κ (ε n) (δ n)
  have hγnn : ∀ n, 0 ≤ γ n := fun n => dpGamma_nonneg (hε n) (hδ n)
  have hτpos : ∀ᶠ n in atTop, 0 < τ n := hτ.eventually_gt_atTop 0
  have hγsq : Tendsto (fun n => γ n ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => sq_nonneg _) ?_ hlam
    filter_upwards [eventually_ge_atTop 1] with n hn
    change γ n ^ 2 ≤ (n : ℝ) * γ n ^ 2
    exact le_mul_of_one_le_left (sq_nonneg _) (by exact_mod_cast hn)
  have hγ0 : Tendsto γ atTop (𝓝 0) := by
    have hh := Real.continuous_sqrt.tendsto 0 |>.comp hγsq
    simpa only [Function.comp_def, Real.sqrt_sq (hγnn _), Real.sqrt_zero] using hh
  have hr : Tendsto r atTop (𝓝 1) := dpCalibrationRatio_tendsto_one_of_gamma
    ε δ hκ0 hκ1 hε hδ hγ0 hκ
      (dpGamma_eventually_pos_of_dpTau_tendsto_atTop ε δ hε hδ hτ)
  have hrnn : ∀ n, 0 ≤ r n := fun n => dpCalibrationRatio_nonneg hκ0 hκ1 (hε n) (hδ n)
  obtain ⟨d, f, hf, hp, _hq, hrefines, ha⟩ :=
    M.exists_refining_histogramPartition_sequence_of_centralL1
  let a := fun j => partitionScoreDeviation M.centerLaw M.score (f j)
  have hann : ∀ j, 0 ≤ a j := fun j => integral_nonneg fun _ => norm_nonneg _
  obtain ⟨ρ, hρ, hU, ω, hωmono, hωnn, hωlim, hrem⟩ := M.exists_frechetRemainder_modulus
  obtain ⟨R₀, m, hRnn, hRtop, hmtop, hRslow, hRa, hRω, hRd, hRv, hρR, htarget⟩ :=
    exists_histogram_target_diagonal hψ W a ha (fun j => d j + 1) τ hτ γ hlam
      ω hωlim hωnn hC₀ hρ
  have hinside : ∀ᶠ n in atTop, ∀ u, ‖A u‖ ≤ R₀ n →
      ‖(τ n)⁻¹ • u‖ ≤ ρ := by
    filter_upwards [hτpos, hρR] with n hτn hρn u hu
    have hu' : ‖u‖ ≤ C₀ * R₀ n := (M.norm_le_scoreWindowRadius_mul hBdd u).trans
      (mul_le_mul_of_nonneg_left hu hC₀)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hτn.le)]
    exact (mul_le_mul_of_nonneg_left hu' (inv_nonneg.mpr hτn.le)).trans
      (by simpa only [div_eq_mul_inv, mul_comm] using hρn)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hinside
  let R := fun n => if N ≤ n then R₀ n else 0
  have hReq : R =ᶠ[atTop] R₀ := (eventually_ge_atTop N).mono fun n hn => ite_eq_left hn
  let D := fun n (u : E p) (S : Dataset X n) => ambientNorm M.centerLaw (fun y =>
    histogramInput (f (m n)) (fun c => (M.centerLaw (f (m n) ⁻¹' {c})).toReal)
      (γ n) S y - ambientScoreDirection M.score u y)
  let x := fun n => histogramProfileErrorBound
    ((C₀ * R₀ n / 2) * (a (m n) + ω (C₀ * R₀ n / τ n)))
    (r n) (γ n) (d (m n) + 1) n 1
  have hx := histogramProfileErrorBound_slowDiagonal
    (a := a) (ω := ω) (d := fun j => d j + 1) (m := m) (τ := τ) (γ := γ)
    (r := r) (R := R₀) (C₀ := C₀) hC₀ hann hωnn
    hRtop hr hγnn hRa hRω hRd hRv
  let P := fun n u => iidLaw (M.modelProbability (M.center + (τ n)⁻¹ • u) : Measure X) n
  have herrorAll : ∀ᶠ n in atTop, ∀ q : ℝ, 0 ≤ q → q ≤ 1 → ∀ u, ‖A u‖ ≤ R₀ n →
      (∫⁻ S, profileFactor q (r n * ambientNorm M.centerLaw (fun y =>
        histogramInput (f (m n)) (fun c => (M.centerLaw (f (m n) ⁻¹' {c})).toReal)
          (γ n) S y - ambientScoreDirection M.score u y)) ∂P n u ≤
        ENNReal.ofReal (Real.exp (x n))) ∧
      (∫⁻ S, profileDefect q (r n * ambientNorm M.centerLaw (fun y =>
        histogramInput (f (m n)) (fun c => (M.centerLaw (f (m n) ⁻¹' {c})).toReal)
          (γ n) S y - ambientScoreDirection M.score u y)) ∂P n u ≤
        ENNReal.ofReal (Real.exp (x n) - 1)) := by
    filter_upwards [hinside, hτpos] with n hins hτn q hq0 hq1 u hu
    have ht := hU _ (hins u hu)
    have hht : u = τ n • ((τ n)⁻¹ • u) := by
      rw [smul_smul, mul_inv_cancel₀ hτn.ne', one_smul]
    have hwindow : ambientWindowProfile M.centerLaw M.score u ≤ R₀ n := by
      change ambientNorm M.centerLaw (fun y => ⟪M.score y, u⟫) ≤ R₀ n
      rw [← dpAmbientScoreMap_norm M.centerLaw M.score
        (M.score_integrable.integrable (by norm_num)) M.score_centered u]
      exact hu
    have hh := M.histogramProfileErrorControl_lintegrals
      (n := n) (h := u) (t := (τ n)⁻¹ • u) (τ := τ n) (γ := γ n)
      (r := r n) (κ := q) (C₀ := C₀) (R := R₀ n)
      (f (m n)) (hf (m n)) (hp (m n))
      hτn rfl (hγnn n) (hrnn n) hq0 hq1 hht ht ω (hrem _ (hins u hu))
      hωmono hωnn hC₀ (hRnn n) hnorm hwindow
    simpa only [P, M.modelProbability_coe_of_mem ht, Fintype.card_option,
      Fintype.card_fin] using hh
  have herror := herrorAll.mono fun n hn => hn κ hκ0 hκ1
  have hlimits := uniform_histogram_error_limits P (fun n u => by dsimp [P]; infer_instance)
    (fun n => {u | ‖A u‖ ≤ R n})
    (fun n => ⟨0, by simp only [Set.mem_ofPred_eq, map_zero, norm_zero]; dsimp [R]; split_ifs; exact hRnn n; exact le_rfl⟩)
    D (fun n u S => by
      exact div_nonneg (integral_nonneg fun y => abs_nonneg _) (by norm_num)) r R x hr hx.1
    (hx.2.congr' (hReq.symm.mono fun n hn => by rw [hn]))
    (by
      filter_upwards [herrorAll, hReq] with n hn hRn q hq0 hq1 u hu
      exact hn q hq0 hq1 u (by simpa only [hRn] using hu)) hκ0 hκ1
  refine ⟨d, f, hf, hp, m, R, hrefines, hmtop, ?_, hRtop.congr' hReq.symm, ?_, ?_, ?_, ?_⟩
  · intro n
    dsimp [R]
    split_ifs
    · exact hRnn n
    · exact le_rfl
  · exact hRslow.congr' (hReq.symm.mono fun n hn => by rw [hn])
  · intro n θ hθ
    obtain ⟨u, hu, rfl⟩ := hθ
    change ‖A u‖ ≤ R n at hu
    by_cases hn : N ≤ n
    · have hu' : ‖A u‖ ≤ R₀ n := by simpa only [R, ite_eq_left hn] using hu
      exact hU _ (hN n hn u hu')
    · have hz : A u = 0 := norm_eq_zero.mp (le_antisymm
        (by simpa only [R, ite_eq_right hn] using hu) (norm_nonneg _))
      have hu0 : u = 0 := hident (hz.trans A.map_zero.symm)
      simpa only [hu0, smul_zero, add_zero] using M.center_mem
  · exact hlimits
  · intro K Est
    refine ⟨?_, ?_, ?_⟩
    · intro n
      apply histogramProfileEstimator_isApproxDP M.centerLaw _ _ _ hκ0 hκ1 K
        (hrnn n) (hγnn n) (hε n) (hδ n)
      exact (dpCalibratedEta_eq_ratio_mul_gamma_of_nonneg hκ0 hκ1 (hε n) (hδ n)).symm.le
    · intro n hη S
      dsimp only [Est]
      by_cases hγ : dpGamma (ε n) (δ n) = 0
      · have ht : dpTau n (ε n) (δ n) = 0 := by simp [dpTau, hγ]
        rw [ht]
        exact histogramProfileEstimator_zero_scale M.centerLaw _ _ _ K _ _ W _ _ S
      · have hr0 : dpCalibrationRatio κ (ε n) (δ n) = 0 := by
          rw [dpCalibrationRatio_eq_eta_div_gamma hγ, hη, zero_div]
        rw [hr0]
        exact histogramProfileEstimator_zero_ratio M.centerLaw _ _ _ K _ W _ _ _ S
    · have hwin : ∀ᶠ n in atTop, ∀ u, ‖A u‖ ≤ R₀ n →
          weightedNorm W (J u) ≤ readoutRadius J W K₀ * R₀ n := by
        filter_upwards [hRtop.eventually_gt_atTop 0] with n hRn u hu
        have hmem : (R₀ n)⁻¹ • u ∈ K₀ := by
          change ‖A ((R₀ n)⁻¹ • u)‖ ≤ 1
          rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hRn.le)]
          exact (inv_mul_le_iff₀ hRn).mpr (by simpa using hu)
        have hb := weightedNorm_le_readoutRadius J W hreadout hmem
        rw [map_smul, weightedNorm_nonneg_smul_impl W hWpsd (inv_nonneg.mpr hRn.le)] at hb
        exact (inv_mul_le_iff₀ hRn).mp hb |>.trans_eq (mul_comm _ _)
      have htarg : ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop, ∀ u ∈ {u | ‖A u‖ ≤ R₀ n},
          weightedNorm W (τ n • (ψ (M.center + (τ n)⁻¹ • u) - ψ M.center) - J u) ≤ e := by
        intro e he
        filter_upwards [htarget e he] with n hn u hu
        exact hn u ((M.norm_le_scoreWindowRadius_mul hBdd u).trans
          (mul_le_mul_of_nonneg_left hu hC₀))
      have hbound := histogramProfileEstimator_windowRisk_limsup_le M.centerLaw hκ0 hκ1 K
        M.score J W hWpsd hreadout hKnonempty (fun n => {u | ‖A u‖ ≤ R₀ n})
        (fun n => d (m n)) (fun n => f (m n)) (fun n => hf (m n)) (fun n => hp (m n)) P
        M.scoreDirection_integrable M.scoreDirection_integral_zero γ r R₀ x
        (fun n => Real.exp (x n) - 1) τ hr (Eventually.of_forall hRnn) hwin hx.1
        (herror.mono fun n hn u hu => (hn u hu).1)
        (herror.mono fun n hn u hu => (hn u hu).2) hx.2 hτ M.center ψ htarg
      refine (limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)).trans hbound
      filter_upwards [hReq] with n hn
      apply mul_le_mul_right
      unfold worstCaseQuadraticRisk
      refine iSup_le fun θ => ?_
      obtain ⟨u, hu, heq⟩ := θ.property
      have ht : M.center + (τ n)⁻¹ • u ∈ U := by rw [← heq]; exact θ.val.property
      have heθ : θ.val = (⟨M.center + (τ n)⁻¹ • u, ht⟩ : U) := Subtype.ext heq
      have hule : u ∈ {u | ‖A u‖ ≤ R₀ n} := by
        change ‖A u‖ ≤ R n at hu
        change ‖A u‖ ≤ R₀ n
        rwa [hn] at hu
      refine le_iSup_of_le u (le_iSup_of_le hule ?_)
      simp only [iidQuadraticRisk, quadraticRisk, heθ, P, M.modelProbability_coe_of_mem ht,
        Est, hn]
      exact le_rfl


set_option maxHeartbeats 2400000 in
/-- `eq:histogram-score-approximation` and `lem:ambient-kernel-implementation`:
one kernel-independent choice of partitions and window gives uniform mean
error tending to zero, exponential factor tending to one, and the window-square
weighted defect tending to zero. The same actual estimator has original-budget
privacy, the exact zero-calibration convention, and the nonlinear target risk bound. -/
theorem exists_histogram_implementation_with_errors
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {p ℓ : ℕ} {μ : Measure X} {U : Set (E p)}
    (M : CentralL1DensityModel μ U)
    (hident : Function.Injective (dpAmbientScoreMap M.centerLaw M.score
      (M.score_integrable.integrable (by norm_num)) M.score_centered))
    (ψ : E p → E ℓ) (J : E p →L[ℝ] E ℓ) (hψ : HasFDerivAt ψ J M.center)
    (W : E ℓ →L[ℝ] E ℓ) (hW : PositiveDefinite W)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 0))
    {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hκ : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ)) :
    ∃ (d : ℕ → ℕ) (f : ∀ j, X → Option (Fin (d j)))
      (hf : ∀ j, Measurable (f j)) (hp : ∀ j c, M.centerLaw (f j ⁻¹' {c}) ≠ 0)
      (m : ℕ → ℕ) (R : ℕ → ℝ),
      let D := fun n (u : E p) (S : Dataset X n) => ambientNorm M.centerLaw (fun y =>
        histogramInput (f (m n)) (fun c => (M.centerLaw (f (m n) ⁻¹' {c})).toReal)
          (dpGamma (ε n) (δ n)) S y - ambientScoreDirection M.score u y)
      let P := fun n (u : E p) => iidLaw
        (M.modelProbability (M.center + (dpTau n (ε n) (δ n))⁻¹ • u) : Measure X) n
      Tendsto m atTop atTop ∧ (∀ n, 0 ≤ R n) ∧ Tendsto R atTop atTop ∧
      Tendsto (fun n => R n / dpTau n (ε n) (δ n)) atTop (𝓝 0) ∧
      (∀ n, (fun u => M.center + (dpTau n (ε n) (δ n))⁻¹ • u) ''
        {u | ‖M.scoreHalfTangentCoordinate u‖ ≤ R n} ⊆ U) ∧
      (Tendsto (fun n => ⨆ u ∈ {u | ‖M.scoreHalfTangentCoordinate u‖ ≤ R n},
        ∫⁻ S, ENNReal.ofReal (D n u S) ∂P n u) atTop (𝓝 0) ∧
      Tendsto (fun n => ⨆ u ∈ {u | ‖M.scoreHalfTangentCoordinate u‖ ≤ R n},
        ∫⁻ S, profileFactor κ (dpCalibrationRatio κ (ε n) (δ n) * D n u S) ∂P n u)
        atTop (𝓝 1) ∧
      Tendsto (fun n => ENNReal.ofReal (R n ^ 2) *
        ⨆ u ∈ {u | ‖M.scoreHalfTangentCoordinate u‖ ≤ R n},
          ∫⁻ S, profileDefect κ (dpCalibrationRatio κ (ε n) (δ n) * D n u S) ∂P n u)
        atTop (𝓝 0)) ∧
      ∀ K : ProfileKernel κ (TangentL1 M.centerLaw) (E ℓ),
        let Est := fun n => histogramProfileEstimator M.centerLaw
          (f (m n)) (hf (m n)) (hp (m n)) K (dpGamma (ε n) (δ n))
          (dpCalibrationRatio κ (ε n) (δ n)) W (ψ M.center) (dpTau n (ε n) (δ n))
          (readoutRadius J W {u | ‖M.scoreHalfTangentCoordinate u‖ ≤ 1} * R n) n
        (∀ n, IsApproxDP (Est n) (ε n) (δ n)) ∧
        (∀ n, dpCalibratedEta κ (ε n) (δ n) = 0 → ∀ S : Dataset X n,
          (Est n).kernel S = Measure.dirac (ψ M.center)) ∧
        limsup (fun n => ENNReal.ofReal ((dpTau n (ε n) (δ n)) ^ 2) *
          worstCaseQuadraticRisk M.modelLaw (fun θ : U => ψ θ.val) (Est n) W
            (M.scoreHalfTangentWindow R (fun n => dpTau n (ε n) (δ n)) n)) atTop ≤
          ambientScoreSliceRisk K M.scoreHalfTangentCoordinate J W := by
  obtain ⟨d, f, hf, hp, m, R, _hrefines, h⟩ :=
    M.exists_refining_histogram_implementation_with_errors hident ψ J hψ W hW ε δ
      hε hδ hτ hlam hκ0 hκ1 hκ
  exact ⟨d, f, hf, hp, m, R, h⟩


set_option maxHeartbeats 2400000 in
/-- `lem:ambient-kernel-implementation`: the partitions and score window are
chosen before the arbitrary ambient kernel. The actual histogram estimator has
original-budget privacy and the original nonlinear target risk bound. -/
theorem exists_histogram_implementation
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {p ℓ : ℕ} {μ : Measure X} {U : Set (E p)}
    (M : CentralL1DensityModel μ U)
    (hident : Function.Injective (dpAmbientScoreMap M.centerLaw M.score
      (M.score_integrable.integrable (by norm_num)) M.score_centered))
    (ψ : E p → E ℓ) (J : E p →L[ℝ] E ℓ) (hψ : HasFDerivAt ψ J M.center)
    (W : E ℓ →L[ℝ] E ℓ) (hW : PositiveDefinite W)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 0))
    {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hκ : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ)) :
    ∃ (d : ℕ → ℕ) (f : ∀ j, X → Option (Fin (d j)))
      (hf : ∀ j, Measurable (f j)) (hp : ∀ j c, M.centerLaw (f j ⁻¹' {c}) ≠ 0)
      (m : ℕ → ℕ) (R : ℕ → ℝ),
      Tendsto m atTop atTop ∧ (∀ n, 0 ≤ R n) ∧ Tendsto R atTop atTop ∧
      Tendsto (fun n => R n / dpTau n (ε n) (δ n)) atTop (𝓝 0) ∧
      (∀ n, (fun u => M.center + (dpTau n (ε n) (δ n))⁻¹ • u) ''
        {u | ‖M.scoreHalfTangentCoordinate u‖ ≤ R n} ⊆ U) ∧
      ∀ K : ProfileKernel κ (TangentL1 M.centerLaw) (E ℓ),
        let Est := fun n => histogramProfileEstimator M.centerLaw
          (f (m n)) (hf (m n)) (hp (m n)) K (dpGamma (ε n) (δ n))
          (dpCalibrationRatio κ (ε n) (δ n)) W (ψ M.center) (dpTau n (ε n) (δ n))
          (readoutRadius J W {u | ‖M.scoreHalfTangentCoordinate u‖ ≤ 1} * R n) n
        (∀ n, IsApproxDP (Est n) (ε n) (δ n)) ∧
        (∀ n, dpCalibratedEta κ (ε n) (δ n) = 0 → ∀ S : Dataset X n,
          (Est n).kernel S = Measure.dirac (ψ M.center)) ∧
        limsup (fun n => ENNReal.ofReal ((dpTau n (ε n) (δ n)) ^ 2) *
          worstCaseQuadraticRisk M.modelLaw (fun θ : U => ψ θ.val) (Est n) W
            (M.scoreHalfTangentWindow R (fun n => dpTau n (ε n) (δ n)) n)) atTop ≤
          ambientScoreSliceRisk K M.scoreHalfTangentCoordinate J W := by
  obtain ⟨d, f, hf, hp, m, R, hm, hRnn, hR, hslow, hinside, _herr, hK⟩ :=
    M.exists_histogram_implementation_with_errors hident ψ J hψ W hW ε δ
      hε hδ hτ hlam hκ0 hκ1 hκ
  exact ⟨d, f, hf, hp, m, R, hm, hRnn, hR, hslow, hinside, hK⟩

end CentralL1DensityModel

end FormalDP
