import FormalDP.Papers.PreciseEfficiency.Efficiency.DP.ProjectiveConstant
import FormalDP.Papers.PreciseEfficiency.Efficiency.DP.PartitionTransport
import FormalDP.Papers.PreciseEfficiency.Geometry.Optimization
import FormalDP.Papers.PreciseEfficiency.Geometry.Unified.Projective
import FormalDP.PrivateStatistics.Risk.AmbientProfileConstant
import FormalDP.PrivateStatistics.Risk.ScalarProfileGaussian
import FormalDP.LinearAlgebra.Factorization
import FormalDP.PrivateStatistics.Risk.Minimax
import FormalDP.Statistics.Experiments.FinitePartition

/-!
# Projective profile constants at the two regime endpoints

`canonicalProjective_zero_eq_ambientProfileConstant` proves the privacy endpoint
`eq:projective-privacy-endpoint` for the actual family of all measurable finite
partitions. Its assumptions are central L¹ integrability, centered scores,
local identifiability, a standard Borel observation space, and positive definite
output loss. The reverse inequality also holds for PSD losses.

The ambient-to-partition direction uses the actual cell-integral contraction
`dpPartitionMassMap` and weighted one-point compactness to exhaust the score
windows with one common kernel. The partition-to-ambient direction precomposes
an actual projected ambient kernel with `dpPartitionEmbedding`, then lets the
L¹ conditional-score residual tend to zero. Neither direction exchanges a
supremum and an infimum formally or assumes an optimal kernel exists.

The original metrics are half L¹. `TangentL1` carries the ordinary L¹ norm,
while `dpAmbientScoreMap` and `dpPartitionScoreMap` encode half the raw score.
The cell-integral map preserves this convention and the conditional-density
embedding is an isometry. All kernel constraints remain global on their input
spaces, including null-probability inputs.

The earlier abstract slice identities and bounded-unprojected-loss interfaces
remain available. The concrete endpoint uses the projected-loss theorem
`dpPartitionProfileConstant_zero_le_projected_ambient`; a global bound on the
unprojected quadratic loss is not a consequence of restricting the targets to
a compact window.

The scalar sampling limit and the zCDP unified-information sampling limit are
separate results. They do not identify the general DP projective constant at
λ→∞.

-/

noncomputable section

open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal NNReal Topology BigOperators

namespace FormalDP

variable {p m : ℕ}

/-! ## Endpoint weights -/

/-- The sampling share `λ/(1+λ)` of `eq:effective-risk-scale`; the coefficient of
the Fisher term in `eq:projective-fisher-lower-bound`. -/
def lambdaWeight (t : ℝ≥0) : ℝ := (t : ℝ) / (1 + (t : ℝ))

/-- The privacy share `1/(1+λ)`, the complementary coefficient in the
transition decomposition. -/
def privacyWeight (t : ℝ≥0) : ℝ := 1 / (1 + (t : ℝ))

theorem lambdaWeight_mem (t : ℝ≥0) : lambdaWeight t ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact div_nonneg t.2 (by positivity)
  · exact div_le_one_of_le₀ (by linarith [t.2]) (by positivity)

@[simp] theorem lambdaWeight_zero : lambdaWeight 0 = 0 := by simp [lambdaWeight]

@[simp] theorem privacyWeight_zero : privacyWeight 0 = 1 := by simp [privacyWeight]

/-- The two shares sum to one; this is the convex decomposition of the
transition constant into its privacy and sampling pieces. -/
theorem lambdaWeight_add_privacyWeight (t : ℝ≥0) :
    lambdaWeight t + privacyWeight t = 1 := by
  have h : (1 : ℝ) + (t : ℝ) ≠ 0 := by positivity
  simp only [lambdaWeight, privacyWeight]
  field_simp
  ring

theorem privacyWeight_tendsto_zero : Tendsto privacyWeight atTop (𝓝 0) := by
  have hcoe : Tendsto (fun t : ℝ≥0 => (t : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hg : Tendsto (fun t : ℝ≥0 => (1 : ℝ) + (t : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left atTop (1 : ℝ) hcoe
  exact hg.const_div_atTop 1

theorem privacyWeight_antitone : Antitone privacyWeight := by
  intro a b hab
  simp only [privacyWeight]
  exact one_div_le_one_div_of_le (by positivity) (by
    have h : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    linarith)

theorem lambdaWeight_eq_one_sub (t : ℝ≥0) :
    lambdaWeight t = 1 - privacyWeight t := by
  linarith [lambdaWeight_add_privacyWeight t]

theorem lambdaWeight_monotone : Monotone lambdaWeight := by
  intro a b hab
  rw [lambdaWeight_eq_one_sub, lambdaWeight_eq_one_sub]
  linarith [privacyWeight_antitone hab]

/-- The sampling share tends to the full Fisher coefficient as `λ → ∞`. -/
theorem lambdaWeight_tendsto_one : Tendsto lambdaWeight atTop (𝓝 1) := by
  have heq : lambdaWeight = fun t : ℝ≥0 => (1 : ℝ) - privacyWeight t := by
    funext t
    exact lambdaWeight_eq_one_sub t
  rw [heq]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub privacyWeight_tendsto_zero

/-! ## Möbius profile: the `(λV + v)/(1+λ)` family -/

/-- The two-endpoint affine--Möbius family `λ ↦ (λ V + v)/(1+λ)`.  `V` is the
sampling coefficient and `v` the privacy coefficient, matching
`(λV + v_κ)/(1+λ)` in the all-regime expression
and its Bernoulli specialization. -/
def mobiusProfile (V v : ℝ) (t : ℝ≥0) : ℝ := ((t : ℝ) * V + v) / (1 + (t : ℝ))

/-- The Möbius profile is the convex combination with weights
`lambdaWeight` and `privacyWeight`. -/
theorem mobiusProfile_eq_weighted (V v : ℝ) (t : ℝ≥0) :
    mobiusProfile V v t = lambdaWeight t * V + privacyWeight t * v := by
  have h : (1 : ℝ) + (t : ℝ) ≠ 0 := by positivity
  simp only [mobiusProfile, lambdaWeight, privacyWeight]
  field_simp

/-- The same family written with the privacy share alone. -/
theorem mobiusProfile_eq_sub (V v : ℝ) (t : ℝ≥0) :
    mobiusProfile V v t = V - (V - v) * privacyWeight t := by
  have h : (1 : ℝ) + (t : ℝ) ≠ 0 := by positivity
  simp only [mobiusProfile, privacyWeight]
  field_simp
  ring

/-- **Privacy endpoint of the Möbius family**: `λ = 0` gives the privacy value. -/
@[simp] theorem mobiusProfile_zero (V v : ℝ) : mobiusProfile V v 0 = v := by
  simp [mobiusProfile]

/-- **Sampling endpoint of the Möbius family**: the *limit* as `λ → ∞` is the
sampling coefficient `V`. -/
theorem mobiusProfile_tendsto (V v : ℝ) :
    Tendsto (fun t : ℝ≥0 => mobiusProfile V v t) atTop (𝓝 V) := by
  have hcoe : Tendsto (fun t : ℝ≥0 => (t : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hg : Tendsto (fun t : ℝ≥0 => (1 : ℝ) + (t : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left atTop (1 : ℝ) hcoe
  have hdiv : Tendsto (fun t : ℝ≥0 => (V - v) / (1 + (t : ℝ))) atTop (𝓝 0) :=
    hg.const_div_atTop (V - v)
  have hlim : Tendsto (fun t : ℝ≥0 => V - (V - v) / (1 + (t : ℝ))) atTop (𝓝 V) := by
    simpa using tendsto_const_nhds.sub hdiv
  refine hlim.congr' ?_
  filter_upwards with t
  have h : (1 : ℝ) + (t : ℝ) ≠ 0 := by positivity
  simp only [mobiusProfile]
  field_simp
  ring

/-- With a sampling coefficient at least as large as the privacy coefficient the
Möbius profile is monotone in `λ`. -/
theorem mobiusProfile_monotone {V v : ℝ} (hv : v ≤ V) :
    Monotone (mobiusProfile V v) := by
  have hVv : 0 ≤ V - v := sub_nonneg.mpr hv
  intro a b hab
  rw [mobiusProfile_eq_sub, mobiusProfile_eq_sub]
  have h := privacyWeight_antitone hab
  nlinarith [hVv, h]

/-- `ℝ≥0∞` form of the sampling endpoint of the Möbius family. -/
theorem ofReal_mobiusProfile_tendsto (V v : ℝ) :
    Tendsto (fun t : ℝ≥0 => ENNReal.ofReal (mobiusProfile V v t)) atTop
      (𝓝 (ENNReal.ofReal V)) :=
  ENNReal.tendsto_ofReal (mobiusProfile_tendsto V v)

/-- `ℝ≥0∞` form of the privacy endpoint of the Möbius family. -/
theorem ofReal_mobiusProfile_zero (V v : ℝ) :
    ENNReal.ofReal (mobiusProfile V v 0) = ENNReal.ofReal v := by
  rw [mobiusProfile_zero]

/-! ## The scalar conditional constant: a genuine λ-family with both endpoints -/

/-- The λ-parametrized weight `λ ↦ λ/(1+λ)` as a point of `Set.Icc 0 1`, the
privacy share coordinate of the unified framework. -/
theorem lambdaWeight_subtype_tendsto_one :
    Tendsto (fun t : ℝ≥0 => (⟨lambdaWeight t, lambdaWeight_mem t⟩ : Set.Icc (0 : ℝ) 1))
      atTop (𝓝 (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1)) := by
  rw [tendsto_subtype_rng]
  simpa using lambdaWeight_tendsto_one

/-- **Sampling endpoint of the scalar transition constant.**

The left-hand side is the exact conditional kernel constant
`⨅_K ⨆_u ∫∫ (z-u)² dK_{√(1+λ)u + √λ g} dN(0,v)` of
`gaussianProfileMinimaxRisk_eq`; its `λ → ∞` *limit* is the Fisher value `v`
(that is, `tr(W J I₀⁻¹ Jᵀ)` for `W = J = 1` and `I₀ = 1/v`).  The constant is not
redefined at `λ = ∞`. -/
theorem gaussianProfileMinimaxRisk_tendsto_sampling (v : ℝ≥0) (κ : ℝ)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    Tendsto (fun t : ℝ≥0 => ⨅ K : ProfileKernel κ ℝ ℝ, ⨆ u : ℝ,
        ∫⁻ g : ℝ, ∫⁻ z : ℝ, ENNReal.ofReal ((z - u) ^ 2)
          ∂K.kernel (Real.sqrt (1 + (t : ℝ)) * u + Real.sqrt (t : ℝ) * g)
          ∂gaussianReal 0 v)
      atTop (𝓝 (ENNReal.ofReal (v : ℝ))) := by
  refine (ofReal_mobiusProfile_tendsto (v : ℝ) (scalarProfileMoment κ)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with t ht
  exact (gaussianProfileMinimaxRisk_eq t v hκ hκ1 ht).symm

/-- **Privacy endpoint of the scalar transition constant**: the evaluating
formula at `λ = 0` is the scalar profile moment `v_κ = scalarProfileMoment κ`,
i.e. the privacy coefficient, with the Gaussian term dropped. -/
theorem gaussianProfileMinimaxRisk_lambda_zero (v : ℝ≥0) (κ : ℝ) :
    ENNReal.ofReal (mobiusProfile (v : ℝ) (scalarProfileMoment κ) 0) =
      ENNReal.ofReal (scalarProfileMoment κ) := by
  rw [mobiusProfile_zero]

/-! ## The λ = 0 endpoint of the conditional projective constant

At `λ = 0` the interpolation `√(1+λ) · B h + √λ · g` degenerates to the
deterministic state `B h`, so the Gaussian state law `G_𝒫` disappears and the
conditional risk becomes the ambient score-slice risk at the deterministic input
`B h`.  This is the structural content of `eq:projective-privacy-endpoint`; the
projective constant is then compared with `ambientProfileConstant`. -/

/-- At `λ = 0` the λ-interpolated conditional risk is the deterministic-input
score-slice risk.  The law `G` is irrelevant: it is integrated against a
constant. -/
theorem dpProjectiveConditionalRisk_zero
    (κ : ℝ) {Ek : Type*} [NormedAddCommGroup Ek] [NormedSpace ℝ Ek] [MeasurableSpace Ek]
    (K : ProfileKernel κ Ek (E m)) (B : E p →L[ℝ] Ek) (G : Measure Ek)
    [IsProbabilityMeasure G]
    (J : E p →L[ℝ] E m) (W : E m →L[ℝ] E m) (h : E p) :
    dpProjectiveConditionalRisk κ K B G J W 0 h =
      ∫⁻ z, quadraticLoss W (J h) z ∂K.kernel (B h) := by
  unfold dpProjectiveConditionalRisk
  simp [Real.sqrt_zero, Real.sqrt_one]

/-- `λ = 0` at the fixed-window level: the window supremum of the
deterministic-input slice risk over `{h : ‖A h‖ ≤ R}`. -/
theorem dpPartitionWindowRisk_zero
    (κ : ℝ) {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {Ek : Type*} [NormedAddCommGroup Ek] [NormedSpace ℝ Ek] [MeasurableSpace Ek]
    (A : E p →L[ℝ] V) (K : ProfileKernel κ Ek (E m)) (B : E p →L[ℝ] Ek)
    (G : Measure Ek) [IsProbabilityMeasure G]
    (J : E p →L[ℝ] E m) (W : E m →L[ℝ] E m) (R : ℝ≥0) :
    dpPartitionWindowRisk κ A K B G J W 0 R =
      ⨆ h : {h : E p // ‖A h‖ ≤ (R : ℝ)},
        ∫⁻ z, quadraticLoss W (J h.1) z ∂K.kernel (B h.1) := by
  unfold dpPartitionWindowRisk
  simp only [dpProjectiveConditionalRisk_zero]

/-- `λ = 0` at the finite-partition level: `G_𝒫` has dropped out, and only the
window restriction on `h` and the kernel input `B h` remain. -/
theorem dpPartitionProfileConstant_zero
    (κ : ℝ) {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {Ek : Type*} [NormedAddCommGroup Ek] [NormedSpace ℝ Ek] [MeasurableSpace Ek]
    (A : E p →L[ℝ] V) (B : E p →L[ℝ] Ek) (G : Measure Ek) [IsProbabilityMeasure G]
    (J : E p →L[ℝ] E m) (W : E m →L[ℝ] E m) (R : ℝ≥0) :
    dpPartitionProfileConstant κ 0 A B G J W R =
      ⨅ K : ProfileKernel κ Ek (E m), ⨆ h : {h : E p // ‖A h‖ ≤ (R : ℝ)},
        ∫⁻ z, quadraticLoss W (J h.1) z ∂K.kernel (B h.1) := by
  unfold dpPartitionProfileConstant
  simp only [dpPartitionWindowRisk_zero]

/-- `λ = 0` at the projective level, written out with the manuscript's
quantifier order and with the state laws `G i` visibly absent. -/
theorem dpProjectiveProfileConstant_zero_eq
    (κ : ℝ) {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type*} {Ek : ι → Type*} [∀ i, NormedAddCommGroup (Ek i)]
    [∀ i, NormedSpace ℝ (Ek i)] [∀ i, MeasurableSpace (Ek i)]
    (A : E p →L[ℝ] V) (B : ∀ i, E p →L[ℝ] (Ek i)) (G : ∀ i, Measure (Ek i))
    [∀ i, IsProbabilityMeasure (G i)]
    (J : E p →L[ℝ] E m) (W : E m →L[ℝ] E m) :
    dpProjectiveProfileConstant κ 0 A B G J W =
      ⨆ R : ℝ≥0, ⨅ i : ι, ⨅ K : ProfileKernel κ (Ek i) (E m),
        ⨆ h : {h : E p // ‖A h‖ ≤ (R : ℝ)},
          ∫⁻ z, quadraticLoss W (J h.1) z ∂K.kernel (B i h.1) := by
  unfold dpProjectiveProfileConstant
  simp only [dpPartitionProfileConstant_zero]

/-- **The `projective ≤ ambient` half of `eq:projective-privacy-endpoint`**, at a
fixed partition and window.

The `λ = 0` finite-partition problem uses a sub-window `{h : ‖A h‖ ≤ R}` of the
ambient parameter space and the same kernel class, so its value is at most the
ambient constant taken at the same kernel input map `B`.  This is the abstract
counterpart of the manuscript's `eq:ambient-partition-risk-bound` direction.

The *window* space `V` and the *kernel input* space `Vk` are independent: the
manuscript's window lives in `E₀` while a partition kernel is fed `E_k`, and only
the latter must be a `ProfileKernel` input space. -/
theorem dpPartitionProfileConstant_zero_le_ambientProfileConstant
    (κ : ℝ) {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {Vk : Type*} [NormedAddCommGroup Vk] [NormedSpace ℝ Vk] [MeasurableSpace Vk]
    (A : E p →L[ℝ] V) (B : E p →L[ℝ] Vk) (G : Measure Vk) [IsProbabilityMeasure G]
    (J : E p →L[ℝ] E m) (W : E m →L[ℝ] E m) (R : ℝ≥0) :
    dpPartitionProfileConstant κ 0 A B G J W R ≤
      ambientProfileConstant κ (fun h => B h) J W := by
  rw [dpPartitionProfileConstant_zero]
  refine le_iInf fun K => ?_
  refine (iInf_le _ K).trans ?_
  unfold ambientScoreSliceRisk
  exact iSup_le fun (h : {h : E p // ‖A h‖ ≤ (R : ℝ)}) =>
    le_iSup (fun h : E p => ∫⁻ z, quadraticLoss W (J h) z ∂K.kernel (B h)) h.1

/-- The projective-level form: for the single-partition family with
`Ek = V`, `B = A`, the `λ = 0` projective constant is at most the ambient
constant. (One partition already suffices for this direction.) -/
theorem dpProjectiveProfileConstant_zero_le_ambientProfileConstant
    (κ : ℝ) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
    (A : E p →L[ℝ] V) (G : Measure V) [IsProbabilityMeasure G]
    (J : E p →L[ℝ] E m) (W : E m →L[ℝ] E m) :
    dpProjectiveProfileConstant κ 0 (ι := PUnit) (Ek := fun _ => V)
        A (fun _ => A) (fun _ => G) J W ≤
      ambientProfileConstant κ A J W := by
  unfold dpProjectiveProfileConstant
  refine iSup_le fun R => (iInf_le _ PUnit.unit).trans ?_
  exact dpPartitionProfileConstant_zero_le_ambientProfileConstant κ A A G J W R

/-- The general family form: a single witness partition `i₀` that shares the
ambient profile space already gives the `projective ≤ ambient` inequality, with
the ambient kernel input map `B i₀`.  No compatibility between the window map
`A` and `B i₀` is needed, since the ambient supremum is unrestricted. -/
theorem dpProjectiveProfileConstant_zero_le_ambientProfileConstant_of_witness
    (κ : ℝ) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
    {ι : Type*} (A : E p →L[ℝ] V) (B : ι → E p →L[ℝ] V) (G : ι → Measure V)
    [∀ i, IsProbabilityMeasure (G i)] (i₀ : ι)
    (J : E p →L[ℝ] E m) (W : E m →L[ℝ] E m) :
    dpProjectiveProfileConstant κ 0 (Ek := fun _ => V) A B G J W ≤
      ambientProfileConstant κ (fun h => B i₀ h) J W := by
  unfold dpProjectiveProfileConstant
  refine iSup_le fun R => (iInf_le _ i₀).trans ?_
  exact dpPartitionProfileConstant_zero_le_ambientProfileConstant κ A (B i₀) (G i₀) J W R

/-! ## The `λ = 0` comparison in normal form

Both sides of the `λ = 0` endpoint `C_proj^{(κ,0)}(J;W) = pCt(W)` can be written
over the *same* window-restricted slice risk

`zeroWindowSliceRisk κ A B K J W R = ⨆ h : {h // ‖A h‖ ≤ R}, ∫⁻ z, ‖z - J h‖²_W ∂K.kernel (B h)`,

the two sides differing only in the order of `⨆_R` and `⨅_K`:

* `ambientProfileConstant κ (fun h => B h) J W = ⨅ K, ⨆ R, …` — the ambient side
  carries **no radius at all** (`A : Θ → V` is an arbitrary map and the
  supremum is over all of `E p`), which is the `R → ∞` limit of the ball family;
* `dpProjectiveProfileConstant κ 0 … = ⨆ R, ⨅ K, …` — the manuscript's
  `sup_{R<∞}`, kept literally *outside* the kernel infimum.

The easy direction `⨆_R ⨅_K ≤ ⨅_K ⨆_R` is
`dpProjectiveProfileConstant_zero_le_ambientProfileConstant` above. The converse
requires exchanging `⨅_K` and `⨆_R` for this family. This is a minimax question
for the window-restricted score-slice risk. The normal forms below isolate
the role of that exchange. The canonical case is treated in
`canonicalProjective_zero_eq_ambientProfileConstant`. -/

/-- The deterministic (`λ = 0`) slice risk of a profile kernel, restricted to the
window ball `{h : ‖A h‖ ≤ R}`.  This is the common object in which both sides of
the `λ = 0` comparison are expressed. -/
def zeroWindowSliceRisk (κ : ℝ) {V Vk : Type*}
    [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Vk] [NormedSpace ℝ Vk] [MeasurableSpace Vk]
    (A : E p →L[ℝ] V) (B : E p →L[ℝ] Vk) (K : ProfileKernel κ Vk (E m))
    (J : E p →L[ℝ] E m) (W : E m →L[ℝ] E m) (R : ℝ≥0) : ℝ≥0∞ :=
  ⨆ h : {h : E p // ‖A h‖ ≤ (R : ℝ)}, ∫⁻ z, quadraticLoss W (J h.1) z ∂K.kernel (B h.1)

theorem dpPartitionWindowRisk_zero_eq_zeroWindowSliceRisk
    (κ : ℝ) {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {Vk : Type*} [NormedAddCommGroup Vk] [NormedSpace ℝ Vk] [MeasurableSpace Vk]
    (A : E p →L[ℝ] V) (K : ProfileKernel κ Vk (E m)) (B : E p →L[ℝ] Vk)
    (G : Measure Vk) [IsProbabilityMeasure G]
    (J : E p →L[ℝ] E m) (W : E m →L[ℝ] E m) (R : ℝ≥0) :
    dpPartitionWindowRisk κ A K B G J W 0 R = zeroWindowSliceRisk κ A B K J W R :=
  dpPartitionWindowRisk_zero κ A K B G J W R

/-- **Exhaustion of the window balls.**  The windows `{h : ‖A h‖ ≤ R}` exhaust
`E p` as `R → ∞`, so for a *fixed* kernel the `⨆_R` of the window-restricted
slice risk is the unrestricted score-slice risk.  This is the step that removes
the radius; it is available pointwise in the kernel and therefore does **not**
by itself give the endpoint. -/
theorem zeroWindowSliceRisk_iSup (κ : ℝ) {V Vk : Type*}
    [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Vk] [NormedSpace ℝ Vk] [MeasurableSpace Vk]
    (A : E p →L[ℝ] V) (B : E p →L[ℝ] Vk) (K : ProfileKernel κ Vk (E m))
    (J : E p →L[ℝ] E m) (W : E m →L[ℝ] E m) :
    (⨆ R : ℝ≥0, zeroWindowSliceRisk κ A B K J W R) =
      ambientScoreSliceRisk K (fun h => B h) J W := by
  refine le_antisymm (iSup_le fun R => ?_) (iSup_le fun h => ?_)
  · exact iSup_le fun h =>
      le_iSup (fun h : E p => ∫⁻ z, quadraticLoss W (J h) z ∂K.kernel (B h)) h.1
  · refine le_trans (le_iSup (fun h' : {h' : E p //
        ‖A h'‖ ≤ ((⟨‖A h‖, norm_nonneg _⟩ : ℝ≥0) : ℝ)} =>
        ∫⁻ z, quadraticLoss W (J h'.1) z ∂K.kernel (B h'.1)) ⟨h, by simp⟩) ?_
    exact le_iSup (fun R : ℝ≥0 => ⨆ h' : {h' : E p // ‖A h'‖ ≤ (R : ℝ)},
        ∫⁻ z, quadraticLoss W (J h'.1) z ∂K.kernel (B h'.1)) ⟨‖A h‖, norm_nonneg _⟩

/-- **Normal form of the ambient constant.**  All the radius has been absorbed:
the ambient profile constant is *itself* a `⨅_K ⨆_R` over the window-restricted
slice risk. -/
theorem ambientProfileConstant_eq_iInf_iSup_zeroWindowSliceRisk
    (κ : ℝ) {V Vk : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Vk] [NormedSpace ℝ Vk] [MeasurableSpace Vk]
    (A : E p →L[ℝ] V) (B : E p →L[ℝ] Vk)
    (J : E p →L[ℝ] E m) (W : E m →L[ℝ] E m) :
    ambientProfileConstant κ (fun h => B h) J W =
      ⨅ K : ProfileKernel κ Vk (E m), ⨆ R : ℝ≥0, zeroWindowSliceRisk κ A B K J W R := by
  unfold ambientProfileConstant
  refine le_antisymm (le_iInf fun K => ?_) (le_iInf fun K => ?_)
  · exact (iInf_le (fun K : ProfileKernel κ Vk (E m) =>
      ambientScoreSliceRisk K (fun h => B h) J W) K).trans
      (le_of_eq (zeroWindowSliceRisk_iSup κ A B K J W).symm)
  · exact (iInf_le (fun K : ProfileKernel κ Vk (E m) =>
      ⨆ R : ℝ≥0, zeroWindowSliceRisk κ A B K J W R) K).trans
      (le_of_eq (zeroWindowSliceRisk_iSup κ A B K J W))

/-- **Normal form of the projective constant.**  The same family of
window-restricted slice risks as in
`ambientProfileConstant_eq_iInf_iSup_zeroWindowSliceRisk`, with `⨆_R` on the
outside and `⨅_i ⨅_K` inside — the manuscript's `sup_{R<∞} inf_𝒫 inf_K`.

Comparing the two normal forms, the converse inequality
`ambientProfileConstant ≤ dpProjectiveProfileConstant κ 0` needs
`⨅_K ⨆_R ≤ ⨆_R ⨅_i ⨅_K` for `g R i K = zeroWindowSliceRisk κ A (B i) K J W R`.
Two issues arise in this comparison. The first is the
minimax exchange `⨅_K ⨆_R ≤ ⨆_R ⨅_K` at a fixed index `i`. The second is the
realization of the *ambient* optimum by a single partition family — the
manuscript's isometric embedding `I_𝒫` together with
`lem:score-approximating-partitions`. -/
theorem dpProjectiveProfileConstant_zero_eq_iSup_iInf_iSup
    (κ : ℝ) {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type*} {Vk : ι → Type*} [∀ i, NormedAddCommGroup (Vk i)]
    [∀ i, NormedSpace ℝ (Vk i)] [∀ i, MeasurableSpace (Vk i)]
    (A : E p →L[ℝ] V) (B : ∀ i, E p →L[ℝ] (Vk i)) (G : ∀ i, Measure (Vk i))
    [∀ i, IsProbabilityMeasure (G i)]
    (J : E p →L[ℝ] E m) (W : E m →L[ℝ] E m) :
    dpProjectiveProfileConstant κ 0 A B G J W =
      ⨆ R : ℝ≥0, ⨅ i : ι, ⨅ K : ProfileKernel κ (Vk i) (E m),
        zeroWindowSliceRisk κ A (B i) K J W R := by
  unfold dpProjectiveProfileConstant
  simp only [dpPartitionProfileConstant_zero, zeroWindowSliceRisk]

variable {X : Type*} [MeasurableSpace X]

/-- **The `λ = 0` endpoint of the manuscript's concrete constant.**  The
finite-partition projective constant of `ProjectivePartition/Profile.lean` — with
`ι = 𝔓₀`, `Ek = E_k`, `V = E₀`, `A = hᵀs₀` — at `λ = 0` is the full-tangent-space
deterministic score-slice problem over the half-`L¹` window
`{h : ‖dpAmbientScoreMap … h‖ ≤ R}`, with the `G_𝒫` state law visibly absent.

This is `eq:projective-privacy-endpoint` with the concretely realized `𝔓₀`; it is
a definitional unfolding plus the abstract `λ = 0` collapse, and asserts nothing
about the *value* of the constant at `λ = 0`. -/
theorem dpProjectivePartitionConstant_zero_eq
    (κ : ℝ) (P₀ : Measure X) [IsProbabilityMeasure P₀] (s₀ : X → E p)
    (hs₀ : Integrable s₀ P₀) (hcenter : ∫ x, s₀ x ∂P₀ = 0)
    (B : ∀ par : DPFinitePartition X, E p →L[ℝ] dpPartitionProfileSpace par.d)
    (G : ∀ par : DPFinitePartition X, Measure (dpPartitionProfileSpace par.d))
    [∀ par, IsProbabilityMeasure (G par)]
    (J : E p →L[ℝ] E m) (W : E m →L[ℝ] E m) :
    dpProjectivePartitionConstant κ 0 P₀ s₀ hs₀ hcenter B G J W =
      ⨆ R : ℝ≥0, ⨅ par : DPFinitePartition X,
        ⨅ K : ProfileKernel κ (dpPartitionProfileSpace par.d) (E m),
          ⨆ h : {h : E p // ‖dpAmbientScoreMap P₀ s₀ hs₀ hcenter h‖ ≤ (R : ℝ)},
            ∫⁻ z, quadraticLoss W (J h.1) z ∂K.kernel (B par h.1) := by
  unfold dpProjectivePartitionConstant
  rw [dpProjectiveProfileConstant_zero_eq]

/-- **`projective ≤ ambient` for the manuscript's concrete constant.**  A single
witness partition `par₀` bounds the whole `⨆_R ⨅_𝔓₀` constant at `λ = 0` by the
ambient profile constant whose kernel lives on that partition's own profile
space `E_k` with kernel input map `B par₀`.

**Careful.**  The right-hand side here is *not* `pCt(W)`: the manuscript's
`pCt(W)` is `ambientProfileConstant κ (hᵀs₀) J W` with the kernel on `E₀`.  Going
from the `E_k`-ambient constant to the `E₀`-ambient one is the `E_k ↪ E₀`
comparison (`lem:fixed-partition-risk-transfer`), which is *not* proved here.
So this theorem is one ingredient of the concrete `V₀ ≤ pCt(W)` direction, not
the whole of it. -/
theorem dpProjectivePartitionConstant_zero_le_ambientProfileConstant
    (κ : ℝ) (P₀ : Measure X) [IsProbabilityMeasure P₀] (s₀ : X → E p)
    (hs₀ : Integrable s₀ P₀) (hcenter : ∫ x, s₀ x ∂P₀ = 0)
    (B : ∀ par : DPFinitePartition X, E p →L[ℝ] dpPartitionProfileSpace par.d)
    (G : ∀ par : DPFinitePartition X, Measure (dpPartitionProfileSpace par.d))
    [∀ par, IsProbabilityMeasure (G par)] (par₀ : DPFinitePartition X)
    (J : E p →L[ℝ] E m) (W : E m →L[ℝ] E m) :
    dpProjectivePartitionConstant κ 0 P₀ s₀ hs₀ hcenter B G J W ≤
      ambientProfileConstant κ (fun h => B par₀ h) J W := by
  unfold dpProjectivePartitionConstant dpProjectiveProfileConstant
  refine iSup_le fun R => (iInf_le _ par₀).trans ?_
  exact dpPartitionProfileConstant_zero_le_ambientProfileConstant κ
    (dpAmbientScoreMap P₀ s₀ hs₀ hcenter) (B par₀) (G par₀) J W R

/-! ## Sampling endpoint of the unified finite-distribution constant -/

/-- **Sampling endpoint along any reparametrization that sends `λ → ∞` to
`β → 1`.**  This is the order-theoretic content of the paper's requirement that
the sampling endpoint be the *limit of the constant*: no value is defined at
`λ = ∞`, only a limit of the existing `unifiedEfficiencyConstant` is taken. -/
theorem unifiedEfficiencyConstant_sampling_endpoint_of_tendsto_one
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (s : Score μ p) {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosSemidef)
    (hI : (operatorMatrix p (fisherInformation s)).PosDef)
    (β : ℝ≥0 → ℝ) (βmem : ∀ t, β t ∈ Set.Icc (0 : ℝ) 1)
    (hβ : Tendsto β atTop (𝓝 1)) :
    Tendsto (fun t : ℝ≥0 => unifiedEfficiencyConstant s W (βmem t)) atTop
      (𝓝 (ENNReal.ofReal (finiteInverseLoss W (operatorMatrix p (fisherInformation s))))) := by
  have hsub : Tendsto (fun t : ℝ≥0 => (⟨β t, βmem t⟩ : Set.Icc (0 : ℝ) 1)) atTop
      (𝓝 (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1)) := by
    rw [tendsto_subtype_rng]
    simpa using hβ
  have hcomp := (unifiedEfficiencyConstant_tendsto_sampling s hW hI).comp hsub
  simpa [Function.comp_def] using hcomp

/-- The sampling endpoint with the canonical λ-parametrization `λ ↦ λ/(1+λ)`. -/
theorem unifiedEfficiencyConstant_lambda_sampling_endpoint
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (s : Score μ p) {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosSemidef)
    (hI : (operatorMatrix p (fisherInformation s)).PosDef) :
    Tendsto (fun t : ℝ≥0 => unifiedEfficiencyConstant s W (lambdaWeight_mem t)) atTop
      (𝓝 (ENNReal.ofReal (finiteInverseLoss W (operatorMatrix p (fisherInformation s))))) :=
  unifiedEfficiencyConstant_sampling_endpoint_of_tendsto_one s hW hI
    lambdaWeight lambdaWeight_mem lambdaWeight_tendsto_one

/-- **Privacy endpoint of the unified finite-distribution constant**, stated in
the λ-parametrization.  This is `unifiedEfficiencyConstant_zero` reindexed; it is
a restatement of existing content and is included only to expose the two
endpoints in the same coordinates. -/
theorem unifiedEfficiencyConstant_lambda_privacy_endpoint
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (s : Score μ p) (W : Matrix (Fin p) (Fin p) ℝ) :
    unifiedEfficiencyConstant s W (lambdaWeight_mem 0) = privateEfficiencyConstant s W := by
  convert unifiedEfficiencyConstant_zero s W using 2
  simp [lambdaWeight]

/-- The unified constant is antitone along the reparametrization
`λ ↦ λ/(1+λ)`: this is `unifiedEfficiencyConstant_antitone` composed with the
monotonicity of the sampling share.  It is a property of the *unified*
fixed-distribution constant along this parametrization, not an assertion about
the manuscript's `λ`-dependence (see the module docstring). -/
theorem unifiedEfficiencyConstant_lambda_antitone
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (s : Score μ p) {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosSemidef)
    (hI : (operatorMatrix p (fisherInformation s)).PosDef) :
    Antitone (fun t : ℝ≥0 => unifiedEfficiencyConstant s W (lambdaWeight_mem t)) := by
  intro a b hab
  exact unifiedEfficiencyConstant_antitone s hW (lambdaWeight_mem a) (lambdaWeight_mem b)
    (lambdaWeight_monotone hab) hI

/-- Every finite-`λ` member of the family is bounded above by its `λ = 0`
member, i.e. by the privacy-endpoint value. -/
theorem unifiedEfficiencyConstant_lambda_le_privacy_endpoint
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (s : Score μ p) {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosSemidef)
    (hI : (operatorMatrix p (fisherInformation s)).PosDef) (t : ℝ≥0) :
    unifiedEfficiencyConstant s W (lambdaWeight_mem t) ≤
      unifiedEfficiencyConstant s W (lambdaWeight_mem 0) :=
  unifiedEfficiencyConstant_lambda_antitone s hW hI (zero_le : (0 : ℝ≥0) ≤ t)

/-! ## The paper's sampling constant `tr(W J I₀⁻¹ Jᵀ)` -/

/-- The cyclic trace identity that rewrites the library's inverse loss
`tr((Jᵀ W J) I₀⁻¹)` into the manuscript's ordering `tr(W J I₀⁻¹ Jᵀ)`. -/
theorem trace_target_inverse_cycle {p m : ℕ}
    (W : Matrix (Fin m) (Fin m) ℝ) (J : Matrix (Fin m) (Fin p) ℝ)
    (I : Matrix (Fin p) (Fin p) ℝ) :
    Matrix.trace (J.transpose * W * J * I⁻¹) =
      Matrix.trace (W * J * I⁻¹ * J.transpose) := by
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_cycle', Matrix.trace_mul_cycle']
  simp only [Matrix.mul_assoc]

/-- **Identification of `tr(W J I₀⁻¹ Jᵀ)`.**  For a possibly rank-deficient target
derivative `J` and any weight `W`, the pullback weight `Jᵀ W J` turns the
library's `finiteInverseLoss` into the manuscript's displayed constant. -/
theorem finiteInverseLoss_pullback_eq_target_trace {p m : ℕ}
    (B : E p →L[ℝ] E m) (W : E m →L[ℝ] E m)
    (I : Matrix (Fin p) (Fin p) ℝ) :
    finiteInverseLoss (operatorMatrix p (pullbackWeight B W)) I =
      Matrix.trace (operatorMatrix m W * rectangularOperatorMatrix B * I⁻¹ *
        (rectangularOperatorMatrix B).transpose) := by
  unfold finiteInverseLoss
  rw [operatorMatrix_pullbackWeight]
  exact trace_target_inverse_cycle (operatorMatrix m W) (rectangularOperatorMatrix B) I

/-- **Sampling endpoint in the manuscript's notation.**  Along `λ ↦ λ/(1+λ)`, the
unified constant for the pullback weight `Jᵀ W J` tends to
`tr(W J I₀⁻¹ Jᵀ)` with `J = rectangularOperatorMatrix B` the matrix of the target
derivative and `I₀ = operatorMatrix p (fisherInformation s)` the Fisher
information. -/
theorem unifiedEfficiencyConstant_target_sampling_endpoint
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (s : Score μ p) {m : ℕ} (B : E p →L[ℝ] E m)
    {W : E m →L[ℝ] E m} (hW : PositiveSemidefinite W)
    (hI : (operatorMatrix p (fisherInformation s)).PosDef) :
    Tendsto (fun t : ℝ≥0 => unifiedEfficiencyConstant s (operatorMatrix p (pullbackWeight B W))
        (lambdaWeight_mem t)) atTop
      (𝓝 (ENNReal.ofReal (Matrix.trace (operatorMatrix m W * rectangularOperatorMatrix B *
        (operatorMatrix p (fisherInformation s))⁻¹ *
        (rectangularOperatorMatrix B).transpose)))) := by
  have hWm : (operatorMatrix p (pullbackWeight B W)).PosSemidef :=
    (operatorMatrix_posSemidef_iff _).mpr (pullbackWeight_positiveSemidefinite B hW)
  have h := unifiedEfficiencyConstant_lambda_sampling_endpoint s hWm hI
  rwa [finiteInverseLoss_pullback_eq_target_trace B W
    (operatorMatrix p (fisherInformation s))] at h

/-! ## Input-side transfer and bounded-loss comparisons

These general interfaces accept an isometry `I` and an approximation bound.
The concrete positive-cell isometry is `dpPartitionEmbedding`; the endpoint
proof below supplies both the score approximation and the output projection.
-/

/-- **Input-side (isometric) transfer of a profile kernel.**  If `I : Ek → V`
preserves distances, then `x ↦ K.kernel (I x)` still satisfies the
`κ`-profile inequality, because that inequality only sees `dist` of the input
pair.  This is the manuscript's `L^𝒫_x = (Π_R ∘ K)_{I_𝒫 x} ∈ 𝒦_κ^m(E_k)`. -/
noncomputable def dpProfileKernelPrecompose {κ : ℝ} {Ek V : Type*}
    [MeasurableSpace Ek] [PseudoMetricSpace Ek] [MeasurableSpace V] [PseudoMetricSpace V]
    (K : ProfileKernel κ V (E m)) (I : Ek → V) (hImeas : Measurable I)
    (hI : ∀ x y, dist (I x) (I y) = dist x y) : ProfileKernel κ Ek (E m) where
  kernel := K.kernel.comap I hImeas
  markov := Kernel.IsMarkovKernel.comap K.kernel hImeas
  profile := fun x y A hA => by
    simpa only [Kernel.comap_apply, hI x y] using K.profile (I x) (I y) A hA

@[simp] theorem dpProfileKernelPrecompose_kernel {κ : ℝ} {Ek V : Type*}
    [MeasurableSpace Ek] [PseudoMetricSpace Ek] [MeasurableSpace V] [PseudoMetricSpace V]
    (K : ProfileKernel κ V (E m)) (I : Ek → V) (hImeas : Measurable I)
    (hI : ∀ x y, dist (I x) (I y) = dist x y) (x : Ek) :
    (dpProfileKernelPrecompose K I hImeas hI).kernel x = K.kernel (I x) :=
  Kernel.comap_apply K.kernel hImeas x

/-- **The transfer half of `eq:ambient-partition-risk-bound`.**  Taking in the
`⨅_K` of the `λ = 0` finite-partition problem the single feasible kernel
`x ↦ K.kernel (I x)` (feasible by `dpProfileKernelPrecompose`), the
window-restricted partition constant is bounded by the ambient kernel's risk at
the *ideal* input `A h`, inflated by the profile modulus evaluated at the actual
distance `dist (I (B h)) (A h)` between the noisy and the ideal input.

This legacy interface assumes the unprojected loss is globally bounded.
For the manuscript projection use `dpPartitionProfileConstant_zero_le_projected_ambient`,
which bounds the composed loss instead. -/
theorem dpPartitionProfileConstant_zero_le_of_ambient_kernel_profile
    (κ : ℝ) {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
    {Ek : Type*} [NormedAddCommGroup Ek] [NormedSpace ℝ Ek] [MeasurableSpace Ek]
    (A : E p →L[ℝ] V) (B : E p →L[ℝ] Ek) (G : Measure Ek) [IsProbabilityMeasure G]
    (J : E p →L[ℝ] E m) (W : E m →L[ℝ] E m) (R : ℝ≥0)
    (K : ProfileKernel κ V (E m))
    (I : Ek → V) (hImeas : Measurable I) (hI : ∀ x y, dist (I x) (I y) = dist x y)
    (Bcap : ℝ≥0)
    (hcap : ∀ (h : {h : E p // ‖A h‖ ≤ (R : ℝ)}), ∀ z,
      quadraticLoss W (J h.1) z ≤ (Bcap : ℝ≥0∞)) :
    dpPartitionProfileConstant κ 0 A B G J W R ≤
      ⨆ h : {h : E p // ‖A h‖ ≤ (R : ℝ)},
        profileFactor κ (dist (I (B h.1)) (A h.1)) *
            (∫⁻ z, quadraticLoss W (J h.1) z ∂K.kernel (A h.1)) +
          (Bcap : ℝ≥0∞) * profileDefect κ (dist (I (B h.1)) (A h.1)) := by
  rw [dpPartitionProfileConstant_zero]
  refine (iInf_le _ (dpProfileKernelPrecompose K I hImeas hI)).trans ?_
  refine iSup_le fun h => ?_
  rw [dpProfileKernelPrecompose_kernel]
  exact (ProfileKernel.loss_lintegral_le_of_profile K (I (B h.1)) (A h.1)
    (quadraticLoss W (J h.1)) (measurable_quadraticLoss W (J h.1)) Bcap (hcap h)).trans
    (le_iSup (fun h : {h : E p // ‖A h‖ ≤ (R : ℝ)} =>
      profileFactor κ (dist (I (B h.1)) (A h.1)) *
          (∫⁻ z, quadraticLoss W (J h.1) z ∂K.kernel (A h.1)) +
        (Bcap : ℝ≥0∞) * profileDefect κ (dist (I (B h.1)) (A h.1))) h)

/-- **`eq:ambient-partition-risk-bound` in the manuscript's modulus form.**
Combining the transfer above with the score-approximation
`dist (I (B h)) (A h) ≤ δ` (`hApprox`) and monotonicity of the profile factor and
defect, the window-restricted partition constant is bounded by
`profileFactor κ δ · pCt-like value + Bcap · profileDefect κ δ`.

With the manuscript's `δ = c_R ‖s₀ − s_𝒫‖_{L²(P₀)}` and
`profileFactor/profileDefect` playing the role of the `ω_κ` modulus, this is
`mfC_𝒫^{(κ,0)}(J;W;R) ≤ pCt(W) + ξ + C_R ω_κ(c_R‖s₀ − s_𝒫‖)` with the ambient
score-slice risk in place of `pCt(W) + ξ`. -/
theorem dpPartitionProfileConstant_zero_le_ambient_add_modulus
    (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
    {Ek : Type*} [NormedAddCommGroup Ek] [NormedSpace ℝ Ek] [MeasurableSpace Ek]
    (A : E p →L[ℝ] V) (B : E p →L[ℝ] Ek) (G : Measure Ek) [IsProbabilityMeasure G]
    (J : E p →L[ℝ] E m) (W : E m →L[ℝ] E m) (R : ℝ≥0)
    (K : ProfileKernel κ V (E m))
    (I : Ek → V) (hImeas : Measurable I) (hI : ∀ x y, dist (I x) (I y) = dist x y)
    (Bcap : ℝ≥0)
    (hcap : ∀ (h : {h : E p // ‖A h‖ ≤ (R : ℝ)}), ∀ z,
      quadraticLoss W (J h.1) z ≤ (Bcap : ℝ≥0∞))
    (δ : ℝ)
    (hApprox : ∀ h : {h : E p // ‖A h‖ ≤ (R : ℝ)}, dist (I (B h.1)) (A h.1) ≤ δ) :
    dpPartitionProfileConstant κ 0 A B G J W R ≤
      profileFactor κ δ * ambientScoreSliceRisk K (fun h => A h) (fun h => J h) W +
        (Bcap : ℝ≥0∞) * profileDefect κ δ := by
  refine (dpPartitionProfileConstant_zero_le_of_ambient_kernel_profile κ A B G J W R
    K I hImeas hI Bcap hcap).trans ?_
  refine iSup_le fun h => ?_
  have hd : dist (I (B h.1)) (A h.1) ≤ δ := hApprox h
  have hd0 : 0 ≤ dist (I (B h.1)) (A h.1) := dist_nonneg
  have hf : profileFactor κ (dist (I (B h.1)) (A h.1)) ≤ profileFactor κ δ :=
    profileFactor_mono_of_le hκ hd
  have hb : profileDefect κ (dist (I (B h.1)) (A h.1)) ≤ profileDefect κ δ :=
    profileDefect_mono_of_le hκ hκ1 hd0 hd
  have hrisk : (∫⁻ z, quadraticLoss W (J h.1) z ∂K.kernel (A h.1)) ≤
      ambientScoreSliceRisk K (fun h => A h) (fun h => J h) W :=
    le_iSup (fun h : E p => ∫⁻ z, quadraticLoss W (J h) z ∂K.kernel (A h)) h.1
  exact add_le_add (mul_le_mul' hf hrisk) (mul_le_mul' le_rfl hb)

/-! ## `I_𝒫` discharged: the transfer half with the concrete embedding

The embedding is `I_𝒫 x = Σ_a (x_a/π_{𝒫,a}) · 1_{B_a}`. This map is
constructed (`Efficiency/DP/ProjectivePartition/Embedding.lean`, §11) as
`dpPartitionEmbedding`, with the isometry `dpPartitionEmbedding_norm`, the distance
identity `dpPartitionEmbedding_dist_eq` and measurability
`dpPartitionEmbedding_measurable` (through the continuous-linear
`dpPartitionEmbeddingCLM`).  The corollary below therefore **discharges** the
`I` / `hImeas` / `hI` parameters of
`dpPartitionProfileConstant_zero_le_of_ambient_kernel_profile` instead of assuming
them, which is the last concrete gap of the λ = 0 reverse noted above.

The partition is taken in the effective-alphabet normal form
`∀ a, π_{𝒫,a} ≠ 0` — by `dpPartitionCellMass_ne_zero_iff` that is exactly "every
label is used and every used cell is `P₀`-non-null" — so this is not an extra
hypothesis but the representative produced by
`dpPartition_exists_categoricalParameter_range` (§10); for an arbitrary `f` one
first passes to that relabeled partition. -/

/-- **The transfer half of `eq:ambient-partition-risk-bound`, with `I_𝒫` no longer
a parameter.**  This is
`dpPartitionProfileConstant_zero_le_of_ambient_kernel_profile` with
`I := dpPartitionEmbedding P₀ f hf hpos`, its isometry supplied by
`dpPartitionEmbedding_dist_eq` and its measurability by
`dpPartitionEmbedding_measurable`. -/
theorem dpPartitionProfileConstant_zero_le_of_ambient_kernel_profile_embedding
    (κ : ℝ) {X : Type*} [MeasurableSpace X] {P₀ : Measure X} [IsProbabilityMeasure P₀]
    (s₀ : X → E p) (hs₀ : Integrable s₀ P₀) (hcenter : ∫ x, s₀ x ∂P₀ = 0)
    {d : ℕ} (f : X → Option (Fin d)) (hf : Measurable f)
    (hpos : ∀ a, dpPartitionCellMass P₀ f a ≠ 0)
    (B : E p →L[ℝ] dpPartitionProfileSpace d)
    (G : Measure (dpPartitionProfileSpace d)) [IsProbabilityMeasure G]
    (J : E p →L[ℝ] E m) (W : E m →L[ℝ] E m) (R : ℝ≥0)
    (K : ProfileKernel κ (TangentL1 P₀) (E m))
    (Bcap : ℝ≥0)
    (hcap : ∀ (h : {h : E p // ‖dpAmbientScoreMap P₀ s₀ hs₀ hcenter h‖ ≤ (R : ℝ)}), ∀ z,
      quadraticLoss W (J h.1) z ≤ (Bcap : ℝ≥0∞)) :
    dpPartitionProfileConstant κ 0 (dpAmbientScoreMap P₀ s₀ hs₀ hcenter) B G J W R ≤
      ⨆ h : {h : E p // ‖dpAmbientScoreMap P₀ s₀ hs₀ hcenter h‖ ≤ (R : ℝ)},
        profileFactor κ (dist (dpPartitionEmbedding P₀ f hf hpos (B h.1))
            (dpAmbientScoreMap P₀ s₀ hs₀ hcenter h.1)) *
          (∫⁻ z, quadraticLoss W (J h.1) z
            ∂K.kernel (dpAmbientScoreMap P₀ s₀ hs₀ hcenter h.1)) +
        (Bcap : ℝ≥0∞) * profileDefect κ (dist (dpPartitionEmbedding P₀ f hf hpos (B h.1))
            (dpAmbientScoreMap P₀ s₀ hs₀ hcenter h.1)) :=
  dpPartitionProfileConstant_zero_le_of_ambient_kernel_profile κ
    (dpAmbientScoreMap P₀ s₀ hs₀ hcenter) B G J W R K
    (dpPartitionEmbedding P₀ f hf hpos)
    (dpPartitionEmbedding_measurable P₀ f hf hpos)
    (fun x y => dpPartitionEmbedding_dist_eq P₀ f hf hpos x y)
    Bcap hcap

/-! ## `hApprox` discharged: the `L²` score-approximation bound

`dpPartitionProfileConstant_zero_le_ambient_add_modulus` takes the score
approximation `dist (I (B h)) (A h) ≤ δ` — `lem:score-approximating-partitions`,
the `hApprox` hypothesis of `eq:ambient-partition-risk-bound` — with `δ` left free.
The corollary below is that theorem with the concrete objects
`I := dpPartitionEmbedding`, `A := dpAmbientScoreMap`, `B := dpPartitionScoreMap`
(the manuscript's `B_𝒫`), and with the **proved** value

`δ := (c_R/2) · ‖s₀ − s_𝒫‖_{L²(P₀)}`,
`c_R = dpPartitionEmbeddingAe_ambientWindowRadius P₀ s₀ hsi hcenter R`,

so that `hApprox` is no longer a hypothesis but
`dpPartitionEmbeddingAe_dist_le_windowRadius_mul`
(`Efficiency/DP/ProjectivePartition.lean`, §13).  Here `s_𝒫 = P₀[s₀ | σ f]` is the
cellwise score sheet, `c_R = sup_{h : ‖A h‖ ≤ R} ‖h‖` depends on **no** partition
(its argument list has no `f`, `d`, `hpos`), and
`‖s₀ − s_𝒫‖_{L²(P₀)}` is a genuine `L²(P₀)` (i.e. `Lp (E p) 2 P₀`) norm.

This is the `mfC_𝒫^{(κ,0)}(J;W;R) ≤ pCt(W) + ξ + C_R ω_κ(c_R‖s₀ − s_𝒫‖ _{L²(P₀)})`
shape of `eq:ambient-partition-risk-bound`, with the ambient score-slice risk in
place of `pCt(W) + ξ`.  `hI`/`hImeas` are discharged exactly as in
`dpPartitionProfileConstant_zero_le_of_ambient_kernel_profile_embedding`.

The two remaining inputs are honest and named: `hK` is the boundedness of the
window `{h : ‖A h‖ ≤ R}` in `E p` — the formal content of the compactness of the
manuscript's `K₀`, and what legitimises `c_R` being the supremum (the window
inequality alone does not bound `‖h‖`, since `A` may have a kernel) — and `Bcap` is
the uniform cap on the local target set. -/

/-- **`eq:ambient-partition-risk-bound` with `hApprox` discharged.**  The
window-restricted partition constant at `λ = 0` is bounded by the ambient
score-slice risk inflated by the *proved* score-approximation
`δ = (c_R/2)‖s₀ − s_𝒫‖_{L²(P₀)}`. -/
theorem dpPartitionProfileConstant_zero_le_ambient_add_modulus_embedding
    (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    {X : Type*} [MeasurableSpace X] {P₀ : Measure X} [IsProbabilityMeasure P₀]
    (s₀ : X → E p) (hsi : Integrable s₀ P₀) (hs₀ : MemLp s₀ 2 P₀)
    (hcenter : ∫ x, s₀ x ∂P₀ = 0)
    {d : ℕ} (f : X → Option (Fin d)) (hf : Measurable f)
    (hpos : ∀ a, dpPartitionCellMass P₀ f a ≠ 0)
    (G : Measure (dpPartitionProfileSpace d)) [IsProbabilityMeasure G]
    (J : E p →L[ℝ] E m) (W : E m →L[ℝ] E m) (R : ℝ≥0)
    (K : ProfileKernel κ (TangentL1 P₀) (E m))
    (Bcap : ℝ≥0)
    (hcap : ∀ (h : {h : E p // ‖dpAmbientScoreMap P₀ s₀ hsi hcenter h‖ ≤ (R : ℝ)}), ∀ z,
      quadraticLoss W (J h.1) z ≤ (Bcap : ℝ≥0∞))
    (hK : BddAbove ((fun h : E p => ‖h‖) ''
      {h : E p | ‖dpAmbientScoreMap P₀ s₀ hsi hcenter h‖ ≤ (R : ℝ)})) :
    dpPartitionProfileConstant κ 0 (dpAmbientScoreMap P₀ s₀ hsi hcenter)
        (dpPartitionScoreMap P₀ s₀ hsi hcenter f hf) G J W R ≤
      profileFactor κ
          (dpPartitionEmbeddingAe_ambientWindowRadius P₀ s₀ hsi hcenter R / 2 *
            ‖dpPartitionEmbeddingAe_scoreResidual P₀ s₀ hs₀ f‖) *
        ambientScoreSliceRisk K (fun h => dpAmbientScoreMap P₀ s₀ hsi hcenter h)
          (fun h => J h) W +
      (Bcap : ℝ≥0∞) * profileDefect κ
          (dpPartitionEmbeddingAe_ambientWindowRadius P₀ s₀ hsi hcenter R / 2 *
            ‖dpPartitionEmbeddingAe_scoreResidual P₀ s₀ hs₀ f‖) :=
  dpPartitionProfileConstant_zero_le_ambient_add_modulus κ hκ hκ1
    (dpAmbientScoreMap P₀ s₀ hsi hcenter)
    (dpPartitionScoreMap P₀ s₀ hsi hcenter f hf) G J W R K
    (dpPartitionEmbedding P₀ f hf hpos)
    (dpPartitionEmbedding_measurable P₀ f hf hpos)
    (fun x y => dpPartitionEmbedding_dist_eq P₀ f hf hpos x y)
    Bcap hcap
    (dpPartitionEmbeddingAe_ambientWindowRadius P₀ s₀ hsi hcenter R / 2 *
      ‖dpPartitionEmbeddingAe_scoreResidual P₀ s₀ hs₀ f‖)
    (dpPartitionEmbeddingAe_dist_le_windowRadius_mul P₀ s₀ hsi hs₀ hcenter f hf hpos R hK)

/-! ## `hApprox` discharged with the **explicit** constant `C₀ · R`

The companion of `dpPartitionProfileConstant_zero_le_ambient_add_modulus_embedding`,
with the manuscript's `C₀ = sup_{‖A u‖ ≤ 1}‖u‖`
(`dpPartitionEmbeddingAe_scoreWindowRadius`, §13b of `ProjectivePartition.lean`) in
place of the `sSup` over the *window*:

`δ = (C₀ · R / 2) · ‖s₀ − s_𝒫‖_{L²(P₀)}`.

The difference is exactly in the hypothesis: the previous version assumes the window
`{h : ‖A h‖ ≤ R}` bounded for the given `R` (`hK`), while this one assumes only the
**unit** ball bounded (`hBdd`), a single condition independent of `R` and of the
partition, and *derives* the window boundedness — hence injectivity of `A`, i.e.
`q₀` being a norm — from it
(`dpPartitionEmbeddingAe_scoreBall_subset_euclideanBall`).  At `R = 0` the explicit
form is the correct one: the window is then `ker A`, which the `sSup` version cannot
control.  Both statements are kept; neither replaces the other (the `K`-indexed §13
statements apply to an arbitrary window set). -/

/-- **`eq:ambient-partition-risk-bound` with the explicit constant.**  The
window-restricted partition constant at `λ = 0` is bounded by the ambient
score-slice risk inflated by
`δ = (C₀·R/2)‖s₀ − s_𝒫‖_{L²(P₀)}`, `C₀ = dpPartitionEmbeddingAe_scoreWindowRadius
P₀ s₀ hsi hcenter`, under the single `R`-independent hypothesis `hBdd` that the unit
score ball is bounded (no `hK`). -/
theorem dpPartitionEmbeddingAe_profileConstant_zero_le_ambient_add_modulus
    (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    {X : Type*} [MeasurableSpace X] {P₀ : Measure X} [IsProbabilityMeasure P₀]
    (s₀ : X → E p) (hsi : Integrable s₀ P₀) (hs₀ : MemLp s₀ 2 P₀)
    (hcenter : ∫ x, s₀ x ∂P₀ = 0)
    {d : ℕ} (f : X → Option (Fin d)) (hf : Measurable f)
    (hpos : ∀ a, dpPartitionCellMass P₀ f a ≠ 0)
    (G : Measure (dpPartitionProfileSpace d)) [IsProbabilityMeasure G]
    (J : E p →L[ℝ] E m) (W : E m →L[ℝ] E m) (R : ℝ≥0)
    (K : ProfileKernel κ (TangentL1 P₀) (E m))
    (Bcap : ℝ≥0)
    (hcap : ∀ (h : {h : E p // ‖dpAmbientScoreMap P₀ s₀ hsi hcenter h‖ ≤ (R : ℝ)}), ∀ z,
      quadraticLoss W (J h.1) z ≤ (Bcap : ℝ≥0∞))
    (hBdd : BddAbove ((fun h : E p => ‖h‖) ''
      {h : E p | ‖dpAmbientScoreMap P₀ s₀ hsi hcenter h‖ ≤ 1})) :
    dpPartitionProfileConstant κ 0 (dpAmbientScoreMap P₀ s₀ hsi hcenter)
        (dpPartitionScoreMap P₀ s₀ hsi hcenter f hf) G J W R ≤
      profileFactor κ
          (dpPartitionEmbeddingAe_scoreWindowRadius P₀ s₀ hsi hcenter * (R : ℝ) / 2 *
            ‖dpPartitionEmbeddingAe_scoreResidual P₀ s₀ hs₀ f‖) *
        ambientScoreSliceRisk K (fun h => dpAmbientScoreMap P₀ s₀ hsi hcenter h)
          (fun h => J h) W +
      (Bcap : ℝ≥0∞) * profileDefect κ
          (dpPartitionEmbeddingAe_scoreWindowRadius P₀ s₀ hsi hcenter * (R : ℝ) / 2 *
            ‖dpPartitionEmbeddingAe_scoreResidual P₀ s₀ hs₀ f‖) :=
  dpPartitionProfileConstant_zero_le_ambient_add_modulus κ hκ hκ1
    (dpAmbientScoreMap P₀ s₀ hsi hcenter)
    (dpPartitionScoreMap P₀ s₀ hsi hcenter f hf) G J W R K
    (dpPartitionEmbedding P₀ f hf hpos)
    (dpPartitionEmbedding_measurable P₀ f hf hpos)
    (fun x y => dpPartitionEmbedding_dist_eq P₀ f hf hpos x y)
    Bcap hcap
    (dpPartitionEmbeddingAe_scoreWindowRadius P₀ s₀ hsi hcenter * (R : ℝ) / 2 *
      ‖dpPartitionEmbeddingAe_scoreResidual P₀ s₀ hs₀ f‖)
    (dpPartitionEmbeddingAe_dist_le_scoreWindowRadius_mul P₀ s₀ hsi hs₀ hcenter f hf hpos R hBdd)

/-! ## Actual all-partition comparison at the privacy endpoint -/

/-- Pull the finite-partition kernel back along the actual cell-integral
contraction. At λ=0 its score-slice risk is unchanged on the fixed window. -/
theorem ambientWindowProfileConstant_le_canonicalPartition_zero
    {X : Type*} [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]
    (s : X → E p) (hs : Integrable s P) (hc : ∫ x, s x ∂P = 0)
    (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (J : E p →L[ℝ] E m) (W : E m →L[ℝ] E m) (R : ℝ≥0)
    {d : ℕ} (f : X → Option (Fin d)) (hf : Measurable f) :
    ambientWindowProfileConstant κ (dpAmbientScoreMap P s hs hc) J W
      {h | ‖dpAmbientScoreMap P s hs hc h‖ ≤ (R : ℝ)} ≤
      dpCanonicalPartitionConstant P s hs hc κ 0 (dpAmbientScoreMap P s hs hc) J W f hf R := by
  unfold dpCanonicalPartitionConstant
  rw [dpPartitionProfileConstant_zero]
  refine le_iInf fun K => ?_
  have hd : ∀ x y : TangentL1 P, dist (dpPartitionMassMap P f hf x)
      (dpPartitionMassMap P f hf y) ≤ dist x y := by
    intro x y
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact dpPartitionMassMap_norm_le P f hf (x - y)
  let K₀ := ProfileKernel.comapOfContraction K (dpPartitionMassMap P f hf)
    (dpPartitionMassMap P f hf).measurable hκ hκ1 hd
  refine iInf_le_of_le K₀ ?_
  refine iSup_le fun h => iSup_le fun hh => ?_
  change (∫⁻ z, quadraticLoss W (J h) z ∂(K₀.kernel (dpAmbientScoreMap P s hs hc h))) ≤ _
  simp only [K₀, ProfileKernel.comapOfContraction, Kernel.comap_apply,
    dpPartitionMassMap_score]
  exact le_iSup (fun h : {h : E p // ‖dpAmbientScoreMap P s hs hc h‖ ≤ (R : ℝ)} =>
    ∫⁻ z, quadraticLoss W (J h.1) z ∂K.kernel
      (dpPartitionScoreMap P s hs hc f hf h.1)) ⟨h, hh⟩

/-- The ambient privacy constant is bounded by the actual full-partition
projective value at λ=0 (`eq:projective-privacy-endpoint`, first direction).
The window exhaustion uses one common compactified kernel, retaining the
supremum-before-infimum order and infinite risks. -/
theorem ambientProfileConstant_le_canonicalProjective_zero
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    (P : Measure X) [IsProbabilityMeasure P]
    (s : X → E p) (hs : Integrable s P) (hc : ∫ x, s x ∂P = 0)
    (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (J : E p →L[ℝ] E m) (W : E m →L[ℝ] E m) (hW : PositiveDefinite W) :
    ambientProfileConstant κ (dpAmbientScoreMap P s hs hc) J W ≤
      dpCanonicalProjectiveConstant P s hs hc κ 0 (dpAmbientScoreMap P s hs hc) J W := by
  letI : Fact ((1 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  letI : SecondCountableTopology (Lp ℝ 1 P) := inferInstance
  let A := dpAmbientScoreMap P s hs hc
  let window := fun j : ℕ => {h : E p | ‖A h‖ ≤ (j : ℝ)}
  have hm : Monotone window := by
    intro i j hij h hh
    exact (show ‖A h‖ ≤ (i : ℝ) from hh).trans (Nat.cast_le.mpr hij)
  have hcover : (⋃ j, window j) = Set.univ := by
    ext h
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact exists_nat_ge ‖A h‖
  rw [ambientProfileConstant_eq_iSup_window κ hκ hκ1 A J W hW window hm hcover]
  refine iSup_le fun j => ?_
  have hj : ambientWindowProfileConstant κ A J W (window j) ≤
      ⨅ par : DPFinitePartition X,
        dpCanonicalPartitionConstant P s hs hc κ 0 A J W par.f par.measurable_f (j : ℝ≥0) := by
    refine le_iInf fun par => ?_
    exact ambientWindowProfileConstant_le_canonicalPartition_zero P s hs hc κ hκ hκ1
      J W (j : ℝ≥0) par.f par.measurable_f
  refine hj.trans ?_
  change (⨅ par : DPFinitePartition X,
    dpCanonicalPartitionConstant P s hs hc κ 0 A J W par.f par.measurable_f (j : ℝ≥0)) ≤
    ⨆ R : ℝ≥0, ⨅ par : DPFinitePartition X,
      dpCanonicalPartitionConstant P s hs hc κ 0 A J W par.f par.measurable_f R
  exact le_iSup (fun R : ℝ≥0 => ⨅ par : DPFinitePartition X,
    dpCanonicalPartitionConstant P s hs hc κ 0 A J W par.f par.measurable_f R) (j : ℝ≥0)


/-- Bounded-loss transfer after an actual output projection. The original
ambient kernel is arbitrary and its unprojected loss may be unbounded. -/
theorem dpPartitionProfileConstant_zero_le_projected_ambient
    (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
    {Ek : Type*} [NormedAddCommGroup Ek] [NormedSpace ℝ Ek] [MeasurableSpace Ek]
    (A : E p →L[ℝ] V) (B : E p →L[ℝ] Ek) (G : Measure Ek) [IsProbabilityMeasure G]
    (J : E p →L[ℝ] E m) (W : E m →L[ℝ] E m) (R : ℝ≥0)
    (K : ProfileKernel κ V (E m))
    (I : Ek → V) (hImeas : Measurable I) (hI : ∀ x y, dist (I x) (I y) = dist x y)
    (π : E m → E m) (hπ : Measurable π) (Bcap : ℝ≥0)
    (hcap : ∀ h : {h : E p // ‖A h‖ ≤ (R : ℝ)}, ∀ z,
      quadraticLoss W (J h.1) (π z) ≤ (Bcap : ℝ≥0∞))
    (hcontract : ∀ h : {h : E p // ‖A h‖ ≤ (R : ℝ)}, ∀ z,
      quadraticLoss W (J h.1) (π z) ≤ quadraticLoss W (J h.1) z)
    (δ : ℝ)
    (hApprox : ∀ h : {h : E p // ‖A h‖ ≤ (R : ℝ)}, dist (I (B h.1)) (A h.1) ≤ δ) :
    dpPartitionProfileConstant κ 0 A B G J W R ≤
      profileFactor κ δ * ambientScoreSliceRisk K A J W +
        (Bcap : ℝ≥0∞) * profileDefect κ δ := by
  rw [dpPartitionProfileConstant_zero]
  let L := dpProfileKernelPrecompose (K.postprocess π hπ) I hImeas hI
  refine iInf_le_of_le L (iSup_le fun h => ?_)
  simp only [L, dpProfileKernelPrecompose_kernel, ProfileKernel.postprocess_kernel]
  rw [lintegral_map (measurable_quadraticLoss W (J h.1)) hπ]
  have hp := K.loss_lintegral_le_of_profile (I (B h.1)) (A h.1)
    (fun z => quadraticLoss W (J h.1) (π z))
    ((measurable_quadraticLoss W (J h.1)).comp hπ) Bcap (hcap h)
  refine hp.trans (add_le_add (mul_le_mul'
    (profileFactor_mono_of_le hκ (hApprox h)) ?_)
    (mul_le_mul_right (profileDefect_mono_of_le hκ hκ1 dist_nonneg (hApprox h)) _))
  exact (lintegral_mono (hcontract h)).trans
    (le_iSup (fun h : E p => ∫⁻ z, quadraticLoss W (J h) z ∂K.kernel (A h)) h.1)

/-- At every original score window, positive-cell approximations and an actual
weighted projection transfer any ambient kernel to the canonical partition
infimum. This uses only central L¹ and injectivity of the score map. -/
theorem canonicalPartition_iInf_zero_le_ambientScoreSliceRisk
    {X : Type*} [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]
    (s : X → E p) (hs : Integrable s P) (hc : ∫ x, s x ∂P = 0)
    (hA : Function.Injective (dpAmbientScoreMap P s hs hc))
    (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (J : E p →L[ℝ] E m) (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    (R : ℝ≥0) (K : ProfileKernel κ (TangentL1 P) (E m)) :
    (⨅ par : DPFinitePartition X,
      dpCanonicalPartitionConstant P s hs hc κ 0 (dpAmbientScoreMap P s hs hc)
        J W par.f par.measurable_f R) ≤
      ambientScoreSliceRisk K (dpAmbientScoreMap P s hs hc) J W := by
  let A := dpAmbientScoreMap P s hs hc
  have hb := dpAmbientScoreMap_bddAbove_unitBall P s hs hc hA
  let C := dpPartitionEmbeddingAe_scoreWindowRadius P s hs hc * (R : ℝ)
  have hC : 0 ≤ C := mul_nonneg
    (dpPartitionEmbeddingAe_scoreWindowRadius_nonneg P s hs hc hb) R.coe_nonneg
  have hbound (h : {h : E p // ‖A h‖ ≤ (R : ℝ)}) : ‖h.1‖ ≤ C :=
    (dpPartitionEmbeddingAe_norm_le_scoreWindowRadius_mul P s hs hc hb h.1).trans
      (mul_le_mul_of_nonneg_left h.2
        (dpPartitionEmbeddingAe_scoreWindowRadius_nonneg P s hs hc hb))
  let r := Real.sqrt ‖W‖ * ‖J‖ * C
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have htgt (h : {h : E p // ‖A h‖ ≤ (R : ℝ)}) : weightedNorm W (J h.1 - 0) ≤ r := by
    rw [sub_zero]
    exact (weightedNorm_le_opNorm W (J h.1)).trans
      ((mul_le_mul_of_nonneg_left (J.le_opNorm h.1) (Real.sqrt_nonneg _)).trans
        (by simpa only [r, mul_assoc] using
          mul_le_mul_of_nonneg_left (hbound h) (mul_nonneg (Real.sqrt_nonneg ‖W‖) (norm_nonneg J))))
  let π := weightedRadialClip W 0 r
  let Bcap : ℝ≥0 := ⟨4 * r ^ 2, by positivity⟩
  have hcap (h : {h : E p // ‖A h‖ ≤ (R : ℝ)}) (z : E m) :
      quadraticLoss W (J h.1) (π z) ≤ (Bcap : ℝ≥0∞) := by
    exact (quadraticLoss_weightedRadialClip_bound W hW 0 r hr (J h.1) (htgt h) z).trans_eq
      (ENNReal.ofReal_eq_coe_nnreal (by positivity))
  have hcontract (h : {h : E p // ‖A h‖ ≤ (R : ℝ)}) (z : E m) :
      quadraticLoss W (J h.1) (π z) ≤ quadraticLoss W (J h.1) z :=
    quadraticLoss_weightedRadialClip_le W hW 0 r hr (J h.1) (htgt h) z
  let δ : ℕ → ℝ := fun n => (C / 2) * (1 / ((n : ℝ) + 1))
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (C / 2)
  have hn (n : ℕ) :
      (⨅ par : DPFinitePartition X,
        dpCanonicalPartitionConstant P s hs hc κ 0 A J W par.f par.measurable_f R) ≤
      profileFactor κ (δ n) * ambientScoreSliceRisk K A J W +
        (Bcap : ℝ≥0∞) * profileDefect κ (δ n) := by
    obtain ⟨d, f, hf, hp, he⟩ := exists_option_positive_partition_L1 (P := P) s hs
      (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)
    have hp' : ∀ a, dpPartitionCellMass P f a ≠ 0 := fun a =>
      mt (dpPartitionCellMass_eq_zero_iff P f a).mp (hp a)
    refine (iInf_le (fun par : DPFinitePartition X =>
      dpCanonicalPartitionConstant P s hs hc κ 0 A J W par.f par.measurable_f R)
        ⟨d, f, hf⟩).trans ?_
    apply dpPartitionProfileConstant_zero_le_projected_ambient κ hκ hκ1 A
      (dpPartitionScoreMap P s hs hc f hf) (dpPartitionGaussianLaw P f hf) J W R K
      (dpPartitionEmbedding P f hf hp') (dpPartitionEmbedding_measurable P f hf hp')
      (fun x y => dpPartitionEmbedding_dist_eq P f hf hp' x y)
      π (weightedRadialClip_measurable W 0 r) Bcap hcap hcontract (δ n)
    intro h
    refine (dpPartitionEmbedding_dist_le_L1_residual P s hs hc f hf hp' h.1).trans ?_
    exact mul_le_mul (div_le_div_of_nonneg_right (hbound h) (by norm_num)) he.le
      (integral_nonneg fun x => norm_nonneg _) (div_nonneg hC (by norm_num))
  have hf : Tendsto (fun n => profileFactor κ (δ n)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, profileFactor, mul_zero, Real.exp_zero, ENNReal.ofReal_one] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (Real.continuous_exp.continuousAt.tendsto.comp (hδ.const_mul κ))
  have hd : Tendsto (fun n => profileDefect κ (δ n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, profileDefect, dpProfileDelta, dpProfilePhi_zero, mul_zero, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((dpProfileDelta_continuous κ).tendsto 0 |>.comp hδ)
  have hmul := ENNReal.Tendsto.mul hf (Or.inl one_ne_zero)
    (tendsto_const_nhds (x := ambientScoreSliceRisk K A J W)) (Or.inr ENNReal.one_ne_top)
  have hdef := ENNReal.Tendsto.mul (tendsto_const_nhds (x := (Bcap : ℝ≥0∞)))
    (Or.inr ENNReal.zero_ne_top) hd (Or.inr ENNReal.coe_ne_top)
  have hlim := hmul.add hdef
  have hlim' : Tendsto (fun n => profileFactor κ (δ n) * ambientScoreSliceRisk K A J W +
      (Bcap : ℝ≥0∞) * profileDefect κ (δ n)) atTop
      (𝓝 (ambientScoreSliceRisk K A J W)) := by
    simpa only [one_mul, mul_zero, add_zero] using hlim
  exact ge_of_tendsto hlim' (Eventually.of_forall hn)

/-- Reverse direction of the privacy endpoint, including PSD losses.
The partition may depend on the window and the approximation accuracy, exactly
as allowed by the projective supremum-before-infimum definition. -/
theorem canonicalProjective_zero_le_ambientProfileConstant
    {X : Type*} [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]
    (s : X → E p) (hs : Integrable s P) (hc : ∫ x, s x ∂P = 0)
    (hA : Function.Injective (dpAmbientScoreMap P s hs hc))
    (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (J : E p →L[ℝ] E m) (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W) :
    dpCanonicalProjectiveConstant P s hs hc κ 0 (dpAmbientScoreMap P s hs hc) J W ≤
      ambientProfileConstant κ (dpAmbientScoreMap P s hs hc) J W := by
  unfold dpCanonicalProjectiveConstant dpProjectiveProfileConstant ambientProfileConstant
  refine iSup_le fun R => le_iInf fun K => ?_
  exact canonicalPartition_iInf_zero_le_ambientScoreSliceRisk P s hs hc hA κ hκ hκ1 J W hW R K

/-- The full privacy endpoint `eq:projective-privacy-endpoint`, with actual
finite partitions, the original half-L¹ score geometry, and all ambient
profile kernels. Includes κ=0,1, zero dimension, and infinite values. -/
theorem canonicalProjective_zero_eq_ambientProfileConstant
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    (P : Measure X) [IsProbabilityMeasure P]
    (s : X → E p) (hs : Integrable s P) (hc : ∫ x, s x ∂P = 0)
    (hA : Function.Injective (dpAmbientScoreMap P s hs hc))
    (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (J : E p →L[ℝ] E m) (W : E m →L[ℝ] E m) (hW : PositiveDefinite W) :
    dpCanonicalProjectiveConstant P s hs hc κ 0 (dpAmbientScoreMap P s hs hc) J W =
      ambientProfileConstant κ (dpAmbientScoreMap P s hs hc) J W := by
  have hWpsd : PositiveSemidefinite W := by
    refine ⟨hW.1, fun x => ?_⟩
    by_cases hx : x = 0
    · simp [hx]
    · exact (hW.2 x hx).le
  exact le_antisymm
    (canonicalProjective_zero_le_ambientProfileConstant P s hs hc hA κ hκ hκ1 J W hWpsd)
    (ambientProfileConstant_le_canonicalProjective_zero P s hs hc κ hκ hκ1 J W hW)


/-- Fisher positivity supplies local identifiability in the L² score version
of the same privacy endpoint, without an external window compactness premise. -/
theorem canonicalProjective_zero_eq_ambientProfileConstant_of_fisher_pos
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    (P : Measure X) [IsProbabilityMeasure P]
    (s : Score P p) (hI : PositiveDefinite (fisherInformation s))
    (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (J : E p →L[ℝ] E m) (W : E m →L[ℝ] E m) (hW : PositiveDefinite W) :
    dpCanonicalProjectiveConstant P s.toFun (s.memLp.integrable (by norm_num)) s.centered
      κ 0 (dpAmbientScoreMap P s.toFun (s.memLp.integrable (by norm_num)) s.centered) J W =
      ambientProfileConstant κ
        (dpAmbientScoreMap P s.toFun (s.memLp.integrable (by norm_num)) s.centered) J W :=
  canonicalProjective_zero_eq_ambientProfileConstant P s.toFun
    (s.memLp.integrable (by norm_num)) s.centered
    (dpAmbientScoreMap_injective_of_fisher_pos P s hI) κ hκ hκ1 J W hW

end FormalDP
