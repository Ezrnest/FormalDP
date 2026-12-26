import FormalDP.PrivateStatistics.Risk.AmbientProfileConstant
import FormalDP.PrivateStatistics.Risk.Minimax
import FormalDP.PrivateStatistics.Risk.ProfileTransfer

/-!
# Papers / PreciseEfficiency / UpperBounds / DP / HistogramRiskTransfer

The fixed-kernel profile risk transfer
`eq:fixed-kernel-profile-transfer` / `eq:ambient-profile-risk-transfer`
in the privacy-attainment argument
(`prop:fixed-kernel-profile-transfer`, `subsec:fixed-kernel-profile-transfer`,
and the "Histogram-to-profile transfer" paragraph of the proof of
`lem:ambient-kernel-implementation`).

## What the manuscript states

Let `K ∈ 𝓚` be a profile kernel with `𝔉_{J,W}(K) < ∞`, let `r > 0`, `R > 0` and
let `h` satisfy `q₀(h) ≤ R`.  For an `E₀`-valued random input `H` and
`Z ~ K_H` (conditionally on `H`), with `D_h = ‖H − rAh‖_{E₀}`,

  `E ‖Π_R(Z/r) − Jh‖²_W ≤ r^{-2} 𝔉_{J,W}(K) E e^{κ D_h}
      + 4Λ_J²R² E Δ_κ(D_h)`.

The proof of the proposition uses the two halves of
`eq:fixed-kernel-projection-bound`:

* projection does not increase the distance to `Jh` (so that the clipped loss is
  dominated by the unclipped loss at the ideal input), and
* the clipped loss is uniformly bounded by `4Λ_J²R²`;

then the ambient profile inequality is applied conditionally on `H` and
averaged.

## Lean objects reused here

* `ProfileKernel.profileRisk_le_of_query_dist_field`
  (`PrivateStatistics/Risk/ProfileTransfer.lean`) is the measurable-input form
  of the ambient profile inequality: it is applied with the *actual* input `H`
  and the *ideal* input `r • A h`, keeping the distance field inside the
  integral (`profileFactor`/`profileDefect` are `e^{κd}` and `Δ_κ(d)`).
* `quadraticLoss_weightedRadialClip_le` and
  `quadraticLoss_weightedRadialClip_bound`
  (`PrivateStatistics/Risk/Minimax.lean`) are exactly the two halves of
  `eq:fixed-kernel-projection-bound` for the weighted radial clip
  `weightedRadialClip W 0 (Λ_J R)`, which is the Lean model of `Π_R`.
* `ambientScoreSliceRisk` (`PrivateStatistics/Risk/AmbientProfileConstant.lean`)
  is the Lean form of the profile constant `𝔉_{J,W}(K)`.

## `ambientScoreSliceRisk` is the manuscript's `𝔉_{J,W}(K)`

`ambientScoreSliceRisk K A J W = ⨆ h, ∫⁻ z, quadraticLoss W (J h) z ∂K.kernel (A h)`
and `ambientProfileConstant κ A J W = ⨅ K, ambientScoreSliceRisk K A J W` are
literally the abstract extension functional of the manuscript, see
`eq:abstract-extension-constant`.

  `𝔉(E,A,J;W) = inf_{K ∈ 𝓚_κ^m(E)} sup_{h ∈ ℝ^p} ∫_{ℝ^m} ‖z − Jh‖²_W K_{Ah}(dz)`.

Both the supremum over `h` and the infimum over `K` are taken over the *whole*
parameter space there as well — the extension constant is defined globally, with
no window restriction — so no relaxation is taking place: the Lean profile
constant is exactly the manuscript's fixed-kernel `𝔉_{J,W}(K)` used in
`prop:fixed-kernel-profile-transfer`, and `ambientProfileConstant` is exactly
`def:privacy-regime-extension-constant`.  Statements in this file may therefore
be read with `ambientScoreSliceRisk K A J W = 𝔉_{J,W}(K)` verbatim.

## `Λ_J`

`readoutRadius J W K₀ = 1 + sup_{h ∈ K₀} ‖Jh‖_W` is the Lean name for `Λ_J`
(with boundedness of `{‖Jh‖_W : h ∈ K₀}` as an explicit hypothesis, since that
finiteness is what the manuscript's `Λ_J` requires);
`weightedNorm_le_readoutRadius` records `‖Jh‖_W ≤ Λ_J` on `K₀` and
`weightedNorm_le_readoutRadius_mul` upgrades it to `‖Jh‖_W ≤ Λ_J R` for `R ≥ 1`,
which is the hypothesis `Jh ∈ 𝓑_R` needed by the projection step.  The main
transfer theorem is stated for an abstract `Λ` satisfying that hypothesis
explicitly, so that a caller with a different `Λ_J` (or a different local set
`K₀`) can still use it.  The window `q₀(h) ≤ R` of the manuscript is present only
through this hypothesis: it is what lets `Jh` sit inside `𝓑_R`, and it is *not* a
restriction on the profile constant.

## What is *not* here

The MGF/concentration step that turns `E e^{κ D_{n,m,h}}` and
`E Δ_κ(D_{n,m,h})` into the explicit `x_{n,m,R}` is a separate obligation, kept
in `UpperBounds/DP/HistogramProfileTransfer.lean`; this file stops at the risk
transfer inequality and the substitution `H = r_n • H_{n,m}`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace FormalDP

/-! ## Measurability of the profile factor and defect

These two continuity/measurability facts are what allow the distance field to be
integrated after the constant factors have been pulled out of the profile
inequality. -/

theorem measurable_profileFactor (κ : ℝ) :
    Measurable (fun d : ℝ => profileFactor κ d) := by
  unfold profileFactor
  exact ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
    (continuous_const.mul continuous_id).measurable)

theorem measurable_profileDefect (κ : ℝ) :
    Measurable (fun d : ℝ => profileDefect κ d) := by
  unfold profileDefect
  exact ENNReal.measurable_ofReal.comp (dpProfileDelta_continuous κ).measurable

/-! ## The readout radius `Λ_J` -/

section ReadoutRadius

variable {p d : ℕ}

/-- The readout radius `Λ_J = 1 + sup_{h ∈ K₀} ‖Jh‖_W` of the main-text
construction: the radius of the loss-weighted ball `𝓑_R` is `Λ_J · R`.  It is
`1 + …` (rather than `sup …`) so that it dominates `‖Jh‖_W` on `K₀` while being
strictly positive even when `J` vanishes on `K₀`.  The supremum is a `sSup` of a
real set: boundedness of the readout norm on `K₀` is carried by the lemmas below
as an explicit hypothesis, since `sup_{h ∈ K₀} ‖Jh‖_W < ∞` is exactly the
hypothesis the manuscript puts on `Λ_J`. -/
def readoutRadius (J : E p → E d) (W : E d →L[ℝ] E d) (K₀ : Set (E p)) : ℝ :=
  1 + sSup ((fun h : E p => weightedNorm W (J h)) '' K₀)

theorem one_le_readoutRadius (J : E p → E d) (W : E d →L[ℝ] E d) {K₀ : Set (E p)}
    (hbdd : BddAbove ((fun h : E p => weightedNorm W (J h)) '' K₀))
    (hK₀ : K₀.Nonempty) : 1 ≤ readoutRadius J W K₀ := by
  obtain ⟨h, hh⟩ := hK₀
  exact le_add_of_nonneg_right
    ((weightedNorm_nonneg W (J h)).trans (le_csSup hbdd ⟨h, hh, rfl⟩))

theorem readoutRadius_pos (J : E p → E d) (W : E d →L[ℝ] E d) {K₀ : Set (E p)}
    (hbdd : BddAbove ((fun h : E p => weightedNorm W (J h)) '' K₀))
    (hK₀ : K₀.Nonempty) : 0 < readoutRadius J W K₀ :=
  lt_of_lt_of_le zero_lt_one (one_le_readoutRadius J W hbdd hK₀)

/-- `Λ_J` dominates the weighted readout norm on the local set `K₀`. -/
theorem weightedNorm_le_readoutRadius (J : E p → E d) (W : E d →L[ℝ] E d)
    {K₀ : Set (E p)} (hbdd : BddAbove ((fun h : E p => weightedNorm W (J h)) '' K₀))
    {h : E p} (hh : h ∈ K₀) :
    weightedNorm W (J h) ≤ readoutRadius J W K₀ :=
  (le_csSup hbdd ⟨h, hh, rfl⟩).trans (le_add_of_nonneg_left zero_le_one)

/-- For `R ≥ 1`, the ball of radius `Λ_J R` contains every readout `Jh`, `h ∈ K₀`;
this is the manuscript's `Jh ∈ 𝓑_R`. -/
theorem weightedNorm_le_readoutRadius_mul (J : E p → E d) (W : E d →L[ℝ] E d)
    {K₀ : Set (E p)} (hbdd : BddAbove ((fun h : E p => weightedNorm W (J h)) '' K₀))
    (hK₀ : K₀.Nonempty) {h : E p} (hh : h ∈ K₀) {R : ℝ} (hR : 1 ≤ R) :
    weightedNorm W (J h) ≤ readoutRadius J W K₀ * R :=
  calc weightedNorm W (J h) ≤ readoutRadius J W K₀ :=
        weightedNorm_le_readoutRadius J W hbdd hh
    _ = readoutRadius J W K₀ * 1 := (mul_one _).symm
    _ ≤ readoutRadius J W K₀ * R :=
        mul_le_mul_of_nonneg_left hR (le_trans zero_le_one (one_le_readoutRadius J W hbdd hK₀))

end ReadoutRadius

/-! ## The weighted quadratic loss is homogeneous in a scaled argument

`quadraticLoss W θ (s • z) = s² · quadraticLoss W (s⁻¹ • θ) z` for `s ≠ 0`.  This
is the algebraic step that turns the projection bound
`‖Π_R(z/r) − Jh‖_W ≤ r⁻¹‖z − J(rh)‖_W` into the factor `c = r^{-2}` multiplying
the *unclipped* profile risk at the ideal input `A (r • h)`. -/

section Scaling

variable {d : ℕ}

theorem quadraticLoss_of_scaled_argument (W : E d →L[ℝ] E d) (θ z : E d) {s : ℝ}
    (hs : s ≠ 0) :
    quadraticLoss W θ (s • z) = ENNReal.ofReal (s ^ 2) * quadraticLoss W (s⁻¹ • θ) z := by
  have hsm : s • (z - s⁻¹ • θ) = s • z - θ := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hs, one_smul]
  have hinner : ⟪s • z - θ, W (s • z - θ)⟫ =
      s ^ 2 * ⟪z - s⁻¹ • θ, W (z - s⁻¹ • θ)⟫ := by
    rw [← hsm, map_smul, real_inner_smul_left, real_inner_smul_right, sq]
    ring
  unfold quadraticLoss
  rw [hinner, ENNReal.ofReal_mul (sq_nonneg s)]

end Scaling

/-! ## Fixed-kernel profile transfer

The general assembly.  `readout` is an arbitrary measurable map playing the role
of `z ↦ Π_R(z/r)`; the two projection properties are the explicit hypotheses
`hbound` and `hcontract`.  The conclusion is
`eq:fixed-kernel-profile-transfer` with the two expectation terms written as
`lintegral`s of `profileFactor κ D_h` (`= e^{κ D_h}`) and `profileDefect κ D_h`
(`= Δ_κ(D_h)`). -/

section Transfer

variable {κ : ℝ} {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [MeasurableSpace X] {p d : ℕ}

/-- **`eq:fixed-kernel-profile-transfer`, abstract readout form.**
For a measurable readout `readout` of the profile output that (i) is uniformly
bounded by `B` on the local ball and (ii) contracts to `c` times the unclipped
quadratic loss at the ideal input `A (r • h)`, the actual risk of the random
input `H` (with `Z ~ K_H` conditionally on `H`) is bounded by `c` times the
ambient profile constant times `E e^{κ D_h}`, plus `B` times `E Δ_κ(D_h)`, where
`D_h = ‖H − rAh‖` enters through `profileFactor`/`profileDefect`.

Reuses `ProfileKernel.profileRisk_le_of_query_dist_field` (the ambient profile
inequality along the actual input `H` and the ideal input `r • A h`) together
with the supremum defining `ambientScoreSliceRisk`. -/
theorem profileRisk_le_of_ambient_readout_transfer
    (K : ProfileKernel κ V (E d)) (A : E p → V) (J : E p → E d)
    (W : E d →L[ℝ] E d)
    (P : Measure X) [IsProbabilityMeasure P]
    (H : X → V) (hH : Measurable H)
    (h : E p) (r : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (readout : E d → E d) (hreadout : Measurable readout)
    (B : NNReal) (c : ℝ≥0∞)
    (hA : A (r • h) = r • A h)
    (hbound : ∀ z, quadraticLoss W (J h) (readout z) ≤ (B : ℝ≥0∞))
    (hcontract : ∀ z, quadraticLoss W (J h) (readout z) ≤
      c * quadraticLoss W (J (r • h)) z) :
    profileRisk K (P.map H) (fun z => quadraticLoss W (J h) (readout z)) ≤
      c * ambientScoreSliceRisk K A J W *
          (∫⁻ x, profileFactor κ (dist (H x) (r • A h)) ∂P) +
        (B : ℝ≥0∞) * (∫⁻ x, profileDefect κ (dist (H x) (r • A h)) ∂P) := by
  have hD : Measurable (fun x : X => dist (H x) (r • A h)) :=
    (continuous_id.dist continuous_const).measurable.comp hH
  have hloss : Measurable (fun z : E d => quadraticLoss W (J h) (readout z)) :=
    (measurable_quadraticLoss W (J h)).comp hreadout
  have hF : Measurable (fun x : X => profileFactor κ (dist (H x) (r • A h))) :=
    (measurable_profileFactor κ).comp hD
  have hΔ : Measurable (fun x : X => profileDefect κ (dist (H x) (r • A h))) :=
    (measurable_profileDefect κ).comp hD
  have hfield := K.profileRisk_le_of_query_dist_field P H (fun _ : X => r • A h) hH
    (fun x : X => dist (H x) (r • A h)) hκ hκ1 (fun _ => le_rfl) _ hloss B hbound
  have hideal : (∫⁻ z, quadraticLoss W (J h) (readout z) ∂K.kernel (r • A h)) ≤
      c * ambientScoreSliceRisk K A J W := by
    calc
      _ ≤ ∫⁻ z, c * quadraticLoss W (J (r • h)) z ∂K.kernel (r • A h) :=
          lintegral_mono hcontract
      _ = c * ∫⁻ z, quadraticLoss W (J (r • h)) z ∂K.kernel (r • A h) :=
          lintegral_const_mul c (measurable_quadraticLoss W (J (r • h)))
      _ ≤ c * ambientScoreSliceRisk K A J W := by
          apply mul_le_mul_right
          rw [← hA]
          exact le_iSup (fun h => ∫⁻ z, quadraticLoss W (J h) z ∂K.kernel (A h)) (r • h)
  refine hfield.trans ?_
  calc
    _ ≤ ∫⁻ x, (c * ambientScoreSliceRisk K A J W) *
          profileFactor κ (dist (H x) (r • A h)) +
          (B : ℝ≥0∞) * profileDefect κ (dist (H x) (r • A h)) ∂P := by
        apply lintegral_mono
        intro x
        exact add_le_add_left ((mul_le_mul_right hideal _).trans
          (le_of_eq (mul_comm _ _))) _
    _ = c * ambientScoreSliceRisk K A J W *
          (∫⁻ x, profileFactor κ (dist (H x) (r • A h)) ∂P) +
        (B : ℝ≥0∞) * (∫⁻ x, profileDefect κ (dist (H x) (r • A h)) ∂P) := by
        rw [lintegral_add_left (hF.const_mul _), lintegral_const_mul _ hF,
          lintegral_const_mul _ hΔ]

end Transfer

/-! ## The manuscript's instantiation with the weighted radial projection -/

section Projection

variable {κ : ℝ} {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [MeasurableSpace X] {p d : ℕ}

/-- **`eq:fixed-kernel-profile-transfer` / `eq:ambient-profile-risk-transfer`.**
With `Π_R` instantiated as the weighted radial clip of radius `Λ_J R`, `D_h` as
`‖H − rAh‖`, `c = r^{-2}` and `B = 4Λ_J²R²`, the risk of the private release
`Z/r` (rounded into the ball, as in the "Histogram-to-profile transfer"
paragraph) obeys exactly the manuscript's two-term bound.

The projection step uses `quadraticLoss_weightedRadialClip_le` (no loss
increase) with the hypothesis `hJh : ‖Jh‖_W ≤ Λ R`, i.e. `Jh ∈ 𝓑_R`, and the
uniform bound `quadraticLoss_weightedRadialClip_bound`.  The factor `r^{-2}` is
`quadraticLoss_of_scaled_argument` together with `rJh = J(rh)`. -/
theorem profileRisk_ambient_projection_transfer
    (K : ProfileKernel κ V (E d)) (A : E p → V) (J : E p → E d)
    (W : E d →L[ℝ] E d) (hW : PositiveSemidefinite W)
    (P : Measure X) [IsProbabilityMeasure P]
    (H : X → V) (hH : Measurable H)
    (h : E p) (r Λ R : ℝ) (hr : 0 < r) (hΛR : 0 ≤ Λ * R)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hJh : weightedNorm W (J h) ≤ Λ * R)
    (hA : A (r • h) = r • A h) (hJ : J (r • h) = r • J h) :
    profileRisk K (P.map H) (fun z => quadraticLoss W (J h)
        (weightedRadialClip W 0 (Λ * R) (r⁻¹ • z))) ≤
      ENNReal.ofReal (r⁻¹ ^ 2) * ambientScoreSliceRisk K A J W *
          (∫⁻ x, profileFactor κ (dist (H x) (r • A h)) ∂P) +
        ENNReal.ofReal (4 * (Λ * R) ^ 2) *
          (∫⁻ x, profileDefect κ (dist (H x) (r • A h)) ∂P) := by
  have hreadout : Measurable (fun z : E d => weightedRadialClip W 0 (Λ * R) (r⁻¹ • z)) :=
    (weightedRadialClip_measurable W 0 (Λ * R)).comp ((measurable_const (a := r⁻¹)).fun_smul measurable_id)
  have hθ : weightedNorm W (J h - 0) ≤ Λ * R := by simpa using hJh
  have hB : ∀ z, quadraticLoss W (J h) (weightedRadialClip W 0 (Λ * R) (r⁻¹ • z)) ≤
      ((Real.toNNReal (4 * (Λ * R) ^ 2) : NNReal) : ℝ≥0∞) := fun z =>
    quadraticLoss_weightedRadialClip_bound W hW 0 (Λ * R) hΛR (J h) hθ (r⁻¹ • z)
  have hc : ∀ z, quadraticLoss W (J h) (weightedRadialClip W 0 (Λ * R) (r⁻¹ • z)) ≤
      ENNReal.ofReal (r⁻¹ ^ 2) * quadraticLoss W (J (r • h)) z := by
    intro z
    refine (quadraticLoss_weightedRadialClip_le W hW 0 (Λ * R) hΛR (J h) hθ
      (r⁻¹ • z)).trans ?_
    rw [quadraticLoss_of_scaled_argument W (J h) z (inv_ne_zero hr.ne'), inv_inv, ← hJ]
  exact profileRisk_le_of_ambient_readout_transfer K A J W P H hH h r hκ hκ1
    (fun z => weightedRadialClip W 0 (Λ * R) (r⁻¹ • z)) hreadout
    (Real.toNNReal (4 * (Λ * R) ^ 2)) (ENNReal.ofReal (r⁻¹ ^ 2)) hA hB hc

/-- **`eq:fixed-kernel-profile-transfer` with the named constant `Λ_J`.**
`readoutRadius J W K₀` is the Lean `Λ_J`; on `K₀` (bounded readout norm) and for
`R ≥ 1` it satisfies the ball-membership hypothesis of
`profileRisk_ambient_projection_transfer`. -/
theorem profileRisk_ambient_projection_transfer_readoutRadius
    (K : ProfileKernel κ V (E d)) (A : E p → V) (J : E p → E d)
    (W : E d →L[ℝ] E d) (hW : PositiveSemidefinite W)
    (P : Measure X) [IsProbabilityMeasure P]
    (H : X → V) (hH : Measurable H)
    {K₀ : Set (E p)} (hbdd : BddAbove ((fun h : E p => weightedNorm W (J h)) '' K₀))
    (hK₀ : K₀.Nonempty)
    (h : E p) (hh : h ∈ K₀) (r R : ℝ) (hr : 0 < r) (hR : 1 ≤ R)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hA : A (r • h) = r • A h) (hJ : J (r • h) = r • J h) :
    profileRisk K (P.map H) (fun z => quadraticLoss W (J h)
        (weightedRadialClip W 0 (readoutRadius J W K₀ * R) (r⁻¹ • z))) ≤
      ENNReal.ofReal (r⁻¹ ^ 2) * ambientScoreSliceRisk K A J W *
          (∫⁻ x, profileFactor κ (dist (H x) (r • A h)) ∂P) +
        ENNReal.ofReal (4 * (readoutRadius J W K₀ * R) ^ 2) *
          (∫⁻ x, profileDefect κ (dist (H x) (r • A h)) ∂P) :=
  profileRisk_ambient_projection_transfer K A J W hW P H hH h r
    (readoutRadius J W K₀) R hr
    (mul_nonneg (le_of_lt (readoutRadius_pos J W hbdd hK₀)) (le_trans zero_le_one hR))
    hκ hκ1 (weightedNorm_le_readoutRadius_mul J W hbdd hK₀ hh hR) hA hJ

/-! ## Finite-sample form: the input is a scaled histogram vector

The "Histogram-to-profile transfer" paragraph of the manuscript substitutes the
actual histogram input `H = r_n H_{n,m}` (the object of
`UpperBounds/DP/HistogramInput.lean`) and records

  `D_{n,m,h} = r_n ‖H_{n,m} − A h‖_{E₀} ≤ r_n (b_{n,m,R} + F_{n,m})`.

The lemma below is the exact substitution step: it rewrites `‖H − r_n A h‖_{E₀}`
under `H = r_n • H_{n,m}`.  It does *not* bound `E e^{κ D}` (that is the MGF
bound `eq:ambient-histogram-mgf` of
`UpperBounds/DP/HistogramFluctuation.lean`, a separate obligation), and it does
not construct `H_{n,m}`. -/

theorem profileRisk_ambient_projection_transfer_scaled_input
    {κ : ℝ} {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [MeasurableSpace X] {p d : ℕ}
    (K : ProfileKernel κ V (E d)) (A : E p → V) (J : E p → E d)
    (W : E d →L[ℝ] E d) (hW : PositiveSemidefinite W)
    (P : Measure X) [IsProbabilityMeasure P]
    (Hnm : X → V) (hHnm : Measurable Hnm)
    (h : E p) (rn Λ R : ℝ) (hrn : 0 < rn) (hΛR : 0 ≤ Λ * R)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hJh : weightedNorm W (J h) ≤ Λ * R)
    (hA : A (rn • h) = rn • A h) (hJ : J (rn • h) = rn • J h) :
    profileRisk K (P.map (fun x => rn • Hnm x)) (fun z => quadraticLoss W (J h)
        (weightedRadialClip W 0 (Λ * R) (rn⁻¹ • z))) ≤
      ENNReal.ofReal (rn⁻¹ ^ 2) * ambientScoreSliceRisk K A J W *
          (∫⁻ x, profileFactor κ (rn * dist (Hnm x) (A h)) ∂P) +
        ENNReal.ofReal (4 * (Λ * R) ^ 2) *
          (∫⁻ x, profileDefect κ (rn * dist (Hnm x) (A h)) ∂P) := by
  have hsmul : Measurable (fun x : X => rn • Hnm x) :=
    (continuous_const_smul rn).measurable.comp hHnm
  have hdist : ∀ x : X, dist (rn • Hnm x) (rn • A h) = rn * dist (Hnm x) (A h) := by
    intro x
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos hrn]
  simpa only [hdist] using profileRisk_ambient_projection_transfer K A J W hW P
    (fun x => rn • Hnm x) hsmul h rn Λ R hrn hΛR hκ hκ1 hJh hA hJ

end Projection

end FormalDP
