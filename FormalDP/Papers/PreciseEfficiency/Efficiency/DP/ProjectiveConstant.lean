import FormalDP.Papers.PreciseEfficiency.Efficiency.DP.Projective
import FormalDP.PrivateStatistics.Risk.AmbientProfileConstant

/-!
# Papers / PreciseEfficiency / Efficiency / DP / ProjectiveConstant

The transition-regime projective constant of
`eq:partition-risk-constant` and
`eq:projective-risk-constant`, together with its finite-partition stage value.

For a finite partition `𝒫` with cell masses `π_𝒫` the manuscript writes

```
(B_𝒫 h)_j   = E_{θ₀}[1_{B_j} hᵀ s₀],
Σ_𝒫         = diag(π_𝒫) - π_𝒫 π_𝒫ᵀ,
G_𝒫         ~ N(0, Σ_𝒫),                        -- supported on E_k, singular
X_h         = √(1+λ) · B_𝒫 h + √λ · G_𝒫,
Z | X_h     ~ K_{X_h},
C_𝒫^{(κ,λ)}(J;W;R) = ⨅_{K ∈ K_κ^m(E_k)} ⨆_{h ∈ R K₀}
    ∫∫ ‖z - J h‖²_W  K_{√(1+λ)B_𝒫 h + √λ G_𝒫}(dz),
C_proj^{(κ,λ)}(J;W) = ⨆_{R<∞} ⨅_{𝒫 ∈ 𝔓₀} C_𝒫^{(κ,λ)}(J;W;R).
```

This file *defines* those two objects (`dpPartitionProfileConstant`,
`dpProjectiveProfileConstant`) instead of treating the whole finite-stage family
as an opaque argument, and records the structural facts that hold at this level.

## What is concrete here

* the inner conditional double integral `dpProjectiveConditionalRisk`, which is
  an integral over the *Gaussian state law* `G` of the profile risk of `K` at
  the interpolated state (no marginal output law is optimized);
* the fixed-window supremum `dpPartitionWindowRisk` over `R K₀`, represented as
  `{h : ‖A h‖ ≤ R}` via the ambient score map `A : E p →L[ℝ] V`;
* the finite-partition value `dpPartitionProfileConstant`, taking the infimum
  over all `ProfileKernel κ Ek (E m)` (this is `K_κ^m(E_k)`);
* the projective value `dpProjectiveProfileConstant`, which keeps the
  manuscript's quantifier order `⨆_{R<∞} ⨅_{𝒫}` literally.

## Order of optimization and partition conventions

1. **No exchange of `sup_R` and `inf_𝒫`.**  The right-hand side of
   `dpProjectiveProfileConstant` is `⨆ R, ⨅ i, …`, exactly the manuscript's
   order.  No lemma exchanging the two is stated, and the order-theoretic shell
   `dpProjectiveCandidate` is only ever used with this order.
2. **No marginal-output-law optimization.**  `dpProjectiveConditionalRisk`
   integrates the loss against `K.kernel (state)`, i.e. the kernel *evaluated at
   the random state*, then averages over the state law `G`.  It is not
   `∫⁻ z, loss z ∂(G.bind K.kernel)`, and the infimum is over kernels rather
   than over their marginals.
3. **No `L¹`-valued Gaussian random element.**  `G_𝒫` enters only through its
   law `G : Measure Ek`; there is no `Ek`-valued random variable and no
   moment/measurability assumption on one.  Nothing assumes `G` is
   positive definite or absolutely continuous: the manuscript's `Σ_𝒫` is
   singular on `ℝ^k` and supported on `E_k`, which is exactly what the abstract
   law `G` is allowed to be.  In particular `Ek` — hence the metric used by the
   `ProfileKernel` inequality and by `√(1+λ)·B h + √λ·g` — is part of the
   supplied geometry; instantiating it by `E_{|𝒫|}` requires the half-`L¹`
   metric `‖x‖ = ½‖x‖₁`, *not* the Euclidean metric of `EuclideanSpace`.
4. **Degenerate `B_𝒫` allowed.**  `B` is an arbitrary continuous linear map.
   No injectivity, rank, or nondegeneracy hypothesis appears anywhere in this
   file, so `B_𝒫 = 0` and other degenerate partitions remain in the category.
5. **Equivalence classes vs. global representatives.**  The partition index
   `ι` (with its family of geometries) is supplied by the caller; nothing here
   quotients by `P₀`-null sets.  The caller must supply the *global partition
   representative* used for counting (null cells merged into a positive-mass
   cell), while `P₀`-null equivalence is available only for the geometry.  The
   partition family is modeled on the directed family `𝔓₀` of finite partitions
   modulo null sets.
6. **`Option (Fin d)` coordinates.**  Using the categorical coordinates
   `Option (Fin d)` / `d = k - 1` for `E_k` would additionally require the
   linear, measurable and *norm* correspondence with the full mass coordinates
   for the partition. This file therefore keeps `Ek` abstract and does not
   silently substitute the Euclidean norm of `E d`.

## Inputs to the projective constant

* `dpProjectiveProfileConstant` takes the partition index `ι`, the family of
  profile input spaces `Ek i`, the score-geometry maps `B i` and the state laws
  `G i` as parameters. For a finite partition `𝒫`, take
  `(B_𝒫 h)_j = E_{θ₀}[1_{B_j} hᵀ s₀]` and let `G_𝒫` be the law of `N(0, Σ_𝒫)`
  on `E_k` equipped with the half-`L¹` metric. The canonical construction
  `dpCanonicalProjectiveConstant` in `PartitionTransport` handles the
  choice of representatives discussed above.
* `V` must be instantiated by the full tangent space `E₀ = L¹₀(P₀)` with the
  half-`L¹` *seminorm* and `A : E p →L[ℝ] V` by `A h = hᵀ s₀`.  The seminormed
  (rather than normed) setting is deliberate: `A` need not be injective.

## What is deliberately *not* built in

The endpoint identifications of `lem:projective-risk-endpoints` are **not** part
of the definitions in any form: `lam` ranges over `ℝ≥0` (the value `λ = ∞` is
not a value of the parameter type — it is reached by a limit, as the manuscript
requires), the interpolation `√(1+λ), √λ` is used literally, and neither
`ambientProfileConstant` nor `tr(W J I₀⁻¹ Jᵀ)` occurs on any right-hand side
below.

## Structural facts proved here

* `dpPartitionWindowRisk_mono`, `dpPartitionProfileConstant_mono`: monotonicity
  of every stage value in the window radius `R` (the `sup_R` is taken along a
  monotone expanding family);
* `dpProjectiveProfileConstant_eq_nat_iSup`: the radius supremum is countably
  cofinal, so it may be indexed by `ℕ`;
* `ProfileKernel.comapOfContraction` and
  `dpPartitionProfileConstant_le_of_coarsening`: refinement monotonicity
  (`eq:partition-risk-monotonicity`), i.e. the coarsening map
  `T : E_{|𝒫'|} → E_{|𝒫|}` with `T B_{𝒫'} = B_𝒫`, `T Σ_{𝒫'} Tᵀ = Σ_𝒫`
  pulls a coarse kernel back to the fine state with the same risk;
* `dpProjectiveProfileConstant_eq_dpProjectiveCandidate` and
  `dpProjectiveProfileConstant_le_liminf_of_finite_stage_lower`: the new
  constant is an instance of the existing order-theoretic shell
  `dpProjectiveCandidate`, so the shell's lower-bound machinery applies to it.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FormalDP

variable {p m : ℕ}

/-! ## The conditional (λ-interpolated) risk -/

/-- The conditional risk of one profile kernel `K` at one already-fixed local
parameter `h`, with the λ-interpolated random state
`√(1+λ) · B h + √λ · g`, `g ~ G`.

This is the inner object of `eq:partition-risk-constant`.  The law `G` is the
*state* law (`G_𝒫`); it is integrated over only after `K` has been evaluated at
the random state, so this is not the risk of a marginal output law.  No
positive-definiteness, absolute continuity or full-support assumption is made
on `G`, matching the singular categorical covariance `Σ_𝒫`. -/
def dpProjectiveConditionalRisk (κ : ℝ)
    {Ek : Type*} [NormedAddCommGroup Ek] [NormedSpace ℝ Ek] [MeasurableSpace Ek]
    (K : ProfileKernel κ Ek (E m)) (B : E p →L[ℝ] Ek) (G : Measure Ek)
    (J : E p →L[ℝ] E m) (W : E m →L[ℝ] E m) (lam : ℝ≥0) (h : E p) : ℝ≥0∞ :=
  ∫⁻ g, ∫⁻ z, quadraticLoss W (J h) z
    ∂K.kernel (Real.sqrt (1 + (lam : ℝ)) • B h + Real.sqrt (lam : ℝ) • g) ∂G

/-! ## The fixed-window supremum -/

/-- The finite-partition window value `⨆_{h ∈ R K₀}` of
`eq:partition-risk-constant`, for one fixed partition geometry and one fixed
profile kernel.

`A : E p →L[ℝ] V` is the ambient score map `A h = hᵀ s₀` into the full tangent
space `V = E₀` (with the half-`L¹` seminorm), so the manuscript's window
`R K₀ = R · {h : q₀(h) ≤ 1}` is represented by `{h : ‖A h‖ ≤ R}`; for `R > 0`
these sets coincide, and the two differ only at `R = 0` (where `{0}` versus
`ker A`), which is immaterial because the value is monotone in `R` and the
supremum is taken over all `R < ∞`.  No injectivity of `A` is assumed. -/
def dpPartitionWindowRisk (κ : ℝ)
    {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {Ek : Type*} [NormedAddCommGroup Ek] [NormedSpace ℝ Ek] [MeasurableSpace Ek]
    (A : E p →L[ℝ] V) (K : ProfileKernel κ Ek (E m)) (B : E p →L[ℝ] Ek)
    (G : Measure Ek) (J : E p →L[ℝ] E m) (W : E m →L[ℝ] E m) (lam : ℝ≥0)
    (R : ℝ≥0) : ℝ≥0∞ :=
  ⨆ h : {h : E p // ‖A h‖ ≤ (R : ℝ)}, dpProjectiveConditionalRisk κ K B G J W lam h.1

/-! ## The finite-partition constant `C_𝒫^{(κ,λ)}(J;W;R)` -/

/-- `eq:partition-risk-constant`: the finite-partition profile constant

```
C_𝒫^{(κ,λ)}(J;W;R) = ⨅_{K ∈ K_κ^m(E_k)} ⨆_{h ∈ R K₀}
  ∫∫ ‖z - J h‖²_W K_{√(1+λ) B_𝒫 h + √λ G_𝒫}(dz),
```

i.e. the infimum over all `κ`-profile Markov kernels on the partition's profile
input space `Ek` (`K_κ^m(E_{|𝒫|})`), taken *after* forming the λ-interpolated
Gaussian state.  The geometry `(A, B, G)` — in particular `B = B_𝒫` and
`G = G_𝒫` — is supplied by the caller; see the module docstring for the
realization obligations and for the caveats that forbid exchanging the
quantifiers.

`G` is required to be a probability law because `G_𝒫` is the law of
`N(0, Σ_𝒫)`.  No such instance is required on `Ek` itself: the profile input
space carries no positivity or dimension condition here. -/
def dpPartitionProfileConstant (κ : ℝ) (lam : ℝ≥0)
    {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {Ek : Type*} [NormedAddCommGroup Ek] [NormedSpace ℝ Ek] [MeasurableSpace Ek]
    (A : E p →L[ℝ] V) (B : E p →L[ℝ] Ek) (G : Measure Ek) [IsProbabilityMeasure G]
    (J : E p →L[ℝ] E m) (W : E m →L[ℝ] E m) (R : ℝ≥0) : ℝ≥0∞ :=
  ⨅ K : ProfileKernel κ Ek (E m), dpPartitionWindowRisk κ A K B G J W lam R

/-! ## The projective constant `C_proj^{(κ,λ)}(J;W)` -/

/-- `eq:projective-risk-constant`: the projective profile constant

```
C_proj^{(κ,λ)}(J;W) = ⨆_{R<∞} ⨅_{𝒫 ∈ 𝔓₀} C_𝒫^{(κ,λ)}(J;W;R).
```

The partition family `𝔓₀` is represented by an explicit index `ι` carrying, for
each partition, its profile input space `Ek i` (the manuscript's `E_{|𝒫|}`,
with the half-`L¹` metric), its score-geometry map `B i` (`B_𝒫`) and its state
law `G i` (`G_𝒫`).  The ambient score map `A` is fixed, as it must be: the
tangent space does not depend on the partition.

The order `⨆ R, ⨅ i` permits a different partition for each window.
The arguments `(ι, Ek, B, G)` specify a family of experiments. In the
canonical case this family comes from finite measurable partitions
modulo `P₀`-null sets. Counting uses global representatives.
See `dpCanonicalProjectiveConstant` for the concrete construction.
-/
def dpProjectiveProfileConstant (κ : ℝ) (lam : ℝ≥0)
    {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type*} {Ek : ι → Type*} [∀ i, NormedAddCommGroup (Ek i)]
    [∀ i, NormedSpace ℝ (Ek i)] [∀ i, MeasurableSpace (Ek i)]
    (A : E p →L[ℝ] V) (B : ∀ i, E p →L[ℝ] (Ek i)) (G : ∀ i, Measure (Ek i))
    [∀ i, IsProbabilityMeasure (G i)]
    (J : E p →L[ℝ] E m) (W : E m →L[ℝ] E m) : ℝ≥0∞ :=
  ⨆ R : ℝ≥0, ⨅ i : ι, dpPartitionProfileConstant κ lam A (B i) (G i) J W R

/-! ## The window supremum is monotone in the radius

The ambient window `R K₀` expands with `R`, so every stage value is monotone.
This is the invariant of the `sup_R` representation: the radius supremum is a
supremum along a monotone family, hence countably cofinal (next section). -/

/-- Enlarging the radius cannot decrease the fixed-window value. -/
theorem dpPartitionWindowRisk_mono (κ : ℝ)
    {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {Ek : Type*} [NormedAddCommGroup Ek] [NormedSpace ℝ Ek] [MeasurableSpace Ek]
    (A : E p →L[ℝ] V) (K : ProfileKernel κ Ek (E m)) (B : E p →L[ℝ] Ek)
    (G : Measure Ek) (J : E p →L[ℝ] E m) (W : E m →L[ℝ] E m) (lam : ℝ≥0)
    {R₁ R₂ : ℝ≥0} (h : R₁ ≤ R₂) :
    dpPartitionWindowRisk κ A K B G J W lam R₁ ≤
      dpPartitionWindowRisk κ A K B G J W lam R₂ := by
  unfold dpPartitionWindowRisk
  refine iSup_le fun h₁ => ?_
  refine le_iSup_of_le (⟨h₁.1, le_trans h₁.2 ?_⟩ : {h : E p // ‖A h‖ ≤ (R₂ : ℝ)}) le_rfl
  exact_mod_cast h

/-- The finite-partition value is monotone in the radius, since it is an
infimum of monotone functions. -/
theorem dpPartitionProfileConstant_mono (κ : ℝ) (lam : ℝ≥0)
    {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {Ek : Type*} [NormedAddCommGroup Ek] [NormedSpace ℝ Ek] [MeasurableSpace Ek]
    (A : E p →L[ℝ] V) (B : E p →L[ℝ] Ek) (G : Measure Ek) [IsProbabilityMeasure G]
    (J : E p →L[ℝ] E m) (W : E m →L[ℝ] E m) :
    Monotone (fun R : ℝ≥0 => dpPartitionProfileConstant κ lam A B G J W R) :=
  fun _ _ h => iInf_mono fun K => dpPartitionWindowRisk_mono κ A K B G J W lam h

/-! ## The radius supremum is countably cofinal -/

/-- The projective constant may be indexed by the natural radii.  This is the
order-theoretic content of the diagonal construction used later in the
manuscript, and it needs only the stage monotonicity proved above; it does not
exchange `sup_R` with `inf_𝒫`. -/
theorem dpProjectiveProfileConstant_eq_nat_iSup (κ : ℝ) (lam : ℝ≥0)
    {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type*} {Ek : ι → Type*} [∀ i, NormedAddCommGroup (Ek i)]
    [∀ i, NormedSpace ℝ (Ek i)] [∀ i, MeasurableSpace (Ek i)]
    (A : E p →L[ℝ] V) (B : ∀ i, E p →L[ℝ] (Ek i)) (G : ∀ i, Measure (Ek i))
    [∀ i, IsProbabilityMeasure (G i)]
    (J : E p →L[ℝ] E m) (W : E m →L[ℝ] E m)
    (hmono : ∀ i, Monotone (fun R : ℝ≥0 =>
      dpPartitionProfileConstant κ lam A (B i) (G i) J W R)) :
    dpProjectiveProfileConstant κ lam A B G J W =
      ⨆ n : ℕ, ⨅ i : ι, dpPartitionProfileConstant κ lam A (B i) (G i) J W (n : ℝ≥0) := by
  unfold dpProjectiveProfileConstant
  apply le_antisymm
  · refine iSup_le fun R => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge R
    refine (iInf_mono fun i => hmono i hn).trans ?_
    exact le_iSup (fun n : ℕ => ⨅ i : ι,
      dpPartitionProfileConstant κ lam A (B i) (G i) J W (n : ℝ≥0)) n
  · refine iSup_le fun n => ?_
    exact le_iSup (fun R : ℝ≥0 => ⨅ i : ι,
      dpPartitionProfileConstant κ lam A (B i) (G i) J W R) n

/-! ## Refinement monotonicity (`eq:partition-risk-monotonicity`)

The coarsening map `T : E_{|𝒫'|} → E_{|𝒫|}` of `lem:partition-refinement-monotonicity`
satisfies `‖T x‖ ≤ ‖x‖`, `T B_{𝒫'} = B_𝒫` and `T Σ_{𝒫'} Tᵀ = Σ_𝒫`.  Pulling a
coarse profile kernel back along `T` therefore reproduces the coarse risk in the
fine Gaussian state, and refining cannot increase the finite-partition value. -/

/-- Pull a profile kernel back along a measurable map that does not increase
distances.  Both profile terms are monotone in the distance, so the pulled-back
kernel satisfies the same profile inequality.  (This belongs to the profile
layer; it is stated here because it is the engine of refinement monotonicity.)

The bounds `0 ≤ κ ≤ 1` are the manuscript's profile range; they are what makes
`profileFactor κ ·` and `profileDefect κ ·` monotone in the distance. -/
def ProfileKernel.comapOfContraction {κ : ℝ} {A B Z : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace Z]
    [PseudoMetricSpace A] [PseudoMetricSpace B]
    (K : ProfileKernel κ A Z) (T : B → A) (hT : Measurable T)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hcontr : ∀ x y : B, dist (T x) (T y) ≤ dist x y) : ProfileKernel κ B Z where
  kernel := K.kernel.comap T hT
  markov := inferInstance
  profile := by
    intro x y U hU
    rw [Kernel.comap_apply', Kernel.comap_apply']
    refine (K.profile (T x) (T y) U hU).trans ?_
    refine add_le_add (mul_le_mul_of_nonneg_right ?_ bot_le) ?_
    · exact profileFactor_mono_of_le hκ (hcontr x y)
    · exact profileDefect_mono_of_le hκ hκ1 dist_nonneg (hcontr x y)

/-- **Refinement monotonicity**: if `𝒫'` refines `𝒫`, then
`C_{𝒫'}^{(κ,λ)}(J;W;R) ≤ C_𝒫^{(κ,λ)}(J;W;R)` on every fixed window.

Here index `2` is the finer partition and index `1` the coarser one, so
`T : E₂ → E₁` is the coarsening map with `B₁ = T ∘ B₂` and `G₁ = G₂.map T`
(the manuscript's `T B_{𝒫'} = B_𝒫` and `T Σ_{𝒫'} Tᵀ = Σ_𝒫`).  The contraction
hypothesis `‖T x‖ ≤ ‖x‖` is exactly the norm inequality
`‖T x‖_{E_{|𝒫|}} ≤ ‖x‖_{E_{|𝒫'|}}` from the manuscript's proof. -/
theorem dpPartitionProfileConstant_le_of_coarsening (κ : ℝ) (lam : ℝ≥0)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [MeasurableSpace E₁]
    [BorelSpace E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [MeasurableSpace E₂]
    [BorelSpace E₂]
    (A : E p →L[ℝ] V) (T : E₂ →L[ℝ] E₁) (hT : ∀ x : E₂, ‖T x‖ ≤ ‖x‖)
    (B₁ : E p →L[ℝ] E₁) (B₂ : E p →L[ℝ] E₂) (hB : B₁ = T.comp B₂)
    (G₁ : Measure E₁) [IsProbabilityMeasure G₁] (G₂ : Measure E₂)
    [IsProbabilityMeasure G₂] (hG : G₁ = G₂.map T)
    (J : E p →L[ℝ] E m) (W : E m →L[ℝ] E m) (R : ℝ≥0) :
    dpPartitionProfileConstant κ lam A B₂ G₂ J W R ≤
      dpPartitionProfileConstant κ lam A B₁ G₁ J W R := by
  refine le_iInf fun K₁ => ?_
  have hcontr : ∀ x y : E₂, dist (T x) (T y) ≤ dist x y := by
    intro x y
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact hT (x - y)
  refine iInf_le_of_le (ProfileKernel.comapOfContraction K₁ T T.continuous.measurable
    hκ hκ1 hcontr) ?_
  unfold dpPartitionWindowRisk
  refine iSup_le fun h => ?_
  refine le_trans ?_ (le_iSup (fun h' : {h : E p // ‖A h‖ ≤ (R : ℝ)} =>
    dpProjectiveConditionalRisk κ K₁ B₁ G₁ J W lam h'.1) h)
  refine le_of_eq ?_
  unfold dpProjectiveConditionalRisk
  simp only [ProfileKernel.comapOfContraction]
  let F : E₁ → ℝ≥0∞ := fun g => ∫⁻ z, quadraticLoss W (J h.1) z
    ∂K₁.kernel (Real.sqrt (1 + (lam : ℝ)) • B₁ h.1 + Real.sqrt (lam : ℝ) • g)
  have hF : Measurable F :=
    (Measurable.lintegral_kernel (κ := K₁.kernel) (measurable_quadraticLoss W (J h.1))).comp
      ((continuous_const.smul continuous_const).add
        (continuous_const.smul continuous_id)).measurable
  have hBh : T (B₂ h.1) = B₁ h.1 := by rw [hB]; rfl
  rw [hG]
  calc ∫⁻ g, ∫⁻ z, quadraticLoss W (J h.1) z
        ∂(K₁.kernel.comap T T.continuous.measurable)
          (Real.sqrt (1 + (lam : ℝ)) • B₂ h.1 + Real.sqrt (lam : ℝ) • g) ∂G₂
      = ∫⁻ g, F (T g) ∂G₂ := by
        apply lintegral_congr
        intro g
        simp only [F, Kernel.comap_apply]
        have hTg : T (Real.sqrt (1 + (lam : ℝ)) • B₂ h.1 + Real.sqrt (lam : ℝ) • g) =
            Real.sqrt (1 + (lam : ℝ)) • B₁ h.1 + Real.sqrt (lam : ℝ) • T g := by
          rw [map_add, map_smul, map_smul, hBh]
        rw [hTg]
    _ = ∫⁻ g, F g ∂(G₂.map T) := (lintegral_map hF T.continuous.measurable).symm

/-! ## Consistency with the order-theoretic shell `dpProjectiveCandidate`

With the partition index `ℕ` and a single profile input space, the new constant
is *definitionally* the shell value whose `stage R j` is the finite-partition
value of the `j`-th geometry.  This is what lets the shell's lower-bound
machinery be applied to the manuscript's constant without re-deriving it. -/

/-- The new projective constant is an instance of `dpProjectiveCandidate`. -/
theorem dpProjectiveProfileConstant_eq_dpProjectiveCandidate (κ : ℝ) (lam : ℝ≥0)
    {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {Ek : Type*} [NormedAddCommGroup Ek] [NormedSpace ℝ Ek] [MeasurableSpace Ek]
    (A : E p →L[ℝ] V) (B : ℕ → E p →L[ℝ] Ek) (G : ℕ → Measure Ek)
    [∀ n, IsProbabilityMeasure (G n)]
    (J : E p →L[ℝ] E m) (W : E m →L[ℝ] E m) :
    dpProjectiveCandidate (fun R (j : ℕ) =>
        dpPartitionProfileConstant κ lam A (B j) (G j) J W R) =
      dpProjectiveProfileConstant κ lam (ι := ℕ) (Ek := fun _ => Ek) A B G J W :=
  rfl

/-- **The shell's finite-stage lower bound applies to the projective constant.**
If every finite-partition value at every radius is below a normalized risk
liminf, then the projective constant is below it as well.  The hypothesis keeps
the manuscript's order: the bound is required for every `R` and every stage
before the projective supremum is taken. -/
theorem dpProjectiveProfileConstant_le_liminf_of_finite_stage_lower
    (κ : ℝ) (lam : ℝ≥0)
    {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {Ek : Type*} [NormedAddCommGroup Ek] [NormedSpace ℝ Ek] [MeasurableSpace Ek]
    (A : E p →L[ℝ] V) (B : ℕ → E p →L[ℝ] Ek) (G : ℕ → Measure Ek)
    [∀ n, IsProbabilityMeasure (G n)]
    (J : E p →L[ℝ] E m) (W : E m →L[ℝ] E m) (risk : ℕ → ℝ≥0∞)
    (hstage : ∀ R j, dpPartitionProfileConstant κ lam A (B j) (G j) J W R ≤
      liminf risk atTop) :
    dpProjectiveProfileConstant κ lam (ι := ℕ) (Ek := fun _ => Ek) A B G J W ≤
      liminf risk atTop := by
  rw [← dpProjectiveProfileConstant_eq_dpProjectiveCandidate κ lam A B G J W]
  exact dpProjectiveCandidate_le_liminf_of_finite_stage_lower _ risk hstage

end FormalDP
