import FormalDP.Papers.PreciseEfficiency.Efficiency.DP.ProjectivePartition.Embedding

/-!
# Uniform approximation of the score on expanding windows

We bound the partition error uniformly on score balls and identify the radius constant.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators RealInnerProductSpace Matrix

namespace FormalDP

variable {X : Type*} [MeasurableSpace X] {p m : ℕ}

/-! ## §13 the window-uniform `L²` control (`lem:score-approximating-partitions`)

§12 identified `dist (I_𝒫 (B_𝒫 h)) (A h)` with the conditional-expectation residual
`½ ∫ |E_{θ₀}(hᵀs₀ | σ f) − hᵀs₀| dP₀`.  The assembly's `hApprox`
(`Efficiency/DP/ProjectiveEndpoints.lean`) needs a bound on that residual that is
uniform over the window and whose constant does not depend on the partition.  This
section supplies it — the **geometric** instantiation of
`lem:score-approximating-partitions`, complementing the measure-theoretic kernel of
`Probability/RefiningPartitions.lean` (`refiningMeasurableSpace`,
`integral_condExp_sq_mono`, `tendsto_condExp_sq`, `tendsto_condExp_inner`,
`tendsto_condExp_gram`).  That file deliberately contains only the *abstract*
`L²`-convergence statements for the refining σ-algebras `𝓖_j`; the cellwise sheet
`s_𝒫`, its conditional-expectation identity, and the window-uniform bound at a
*fixed* partition `f` — what is needed here — are not among them and are supplied
below.

* `dpPartitionEmbeddingAe_scoreSheet` is `s_𝒫 = P₀[s₀ | σ f]`, the cellwise-constant
  sheet; `…_scoreSheet_memLp` records `s_𝒫 ∈ L²(P₀)` from `MemLp.condExp` (a score
  `s₀ : Score P₀ p` supplies the hypothesis through `Score.memLp`, so no new
  `L²(P₀)` theory is introduced);
* `dpPartitionEmbeddingAe_inner_scoreSheet` is the **vector form** of
  `E_{θ₀}(hᵀs₀ | σ f) = hᵀs_𝒫`, an instance of
  `ContinuousLinearMap.comp_condExp_comm` for `T = innerSL ℝ h`, and
  `dpPartitionEmbeddingAe_coeFn_condExp_scoreSheet` is its interface to §12 (the
  conditional expectation in the representative of `I_𝒫 (B_𝒫 h)` replaced by
  `hᵀs_𝒫`);
* `dpPartitionEmbeddingAe_scoreResidual` and `…_scoreResidualDirection` are the
  honest `L²(P₀)` elements `s₀ − s_𝒫 ∈ Lp (E p) 2 P₀` and
  `hᵀ(s₀ − s_𝒫) ∈ Lp ℝ 2 P₀`;
* the window constant is `dpPartitionEmbeddingAe_windowRadius K = sup_{h∈K}‖h‖`, a
  quantity whose **only** input is `K` — in particular it depends on no partition —
  and the uniform control is
  `dpPartitionEmbeddingAe_norm_scoreResidualDirection_le_windowRadius`;
* `dpPartitionEmbeddingAe_dist_le_windowRadius_mul` is the `hApprox` shape
  `dist (I_𝒫 (B_𝒫 h)) (A h) ≤ (c_R/2) ‖s₀ − s_𝒫‖_{L²(P₀)}` for `h` in the window,
  the `½ ∫ |·| ≤ ½ ‖·‖_{L¹} ≤ ½ ‖·‖_{L²}` step being
  `dpPartitionEmbeddingAe_integral_abs_le_norm_scoreResidualDirection`
  (`eLpNorm_le_eLpNorm_of_exponent_le`, i.e. `L²(P₀) ⊆ L¹(P₀)` since `P₀` is a
  probability measure).

**Honest caveat on the window.**  The manuscript's `RK₀ = R·K₀` is compact, hence
bounded in `E_k`.  Here the window is encoded by the inequality `‖A h‖ ≤ R`, which
does *not* bound `‖h‖` on its own (`A` may have a kernel), so every window-uniform
statement below carries the explicit hypothesis `BddAbove (‖·‖ '' RK₀)`.  This is
the formal content of the compactness of `K₀`, not an artefact; without it
`dpPartitionEmbeddingAe_windowRadius` is *not* the supremum and **no** bound is
claimed (nothing is silently substituted for it). -/

section Step6

/-- **The cellwise score sheet `s_𝒫`.**  `dpPartitionEmbeddingAe_scoreSheet P₀ s₀ f`
is the vector-valued conditional expectation `P₀[s₀ | σ f]`: constant on the cells
of `f`, equal there to the cellwise average of `s₀`.  It is the `s_{𝒫}` of
`lem:score-approximating-partitions`.  No positivity hypothesis on the cell masses
is needed: unlike `I_𝒫` (§11), the sheet is well defined for an arbitrary finite
measurable partition. -/
noncomputable def dpPartitionEmbeddingAe_scoreSheet (P₀ : Measure X) (s₀ : X → E p) {d : ℕ}
    (f : X → Option (Fin d)) : X → E p :=
  P₀[s₀ | MeasurableSpace.comap f inferInstance]

/-- **`s_𝒫 ∈ L²(P₀)`.**  Taking a conditional expectation does not increase the
`L²` norm (`MemLp.condExp`), so the square-integrability of `s₀` passes to the
sheet.  This is where the `L²(P₀)` structure used below comes from; no new theory
is introduced. -/
theorem dpPartitionEmbeddingAe_scoreSheet_memLp (P₀ : Measure X) {s₀ : X → E p}
    (hs₀ : MemLp s₀ 2 P₀) {d : ℕ} (f : X → Option (Fin d)) :
    MemLp (dpPartitionEmbeddingAe_scoreSheet P₀ s₀ f) 2 P₀ :=
  hs₀.condExp (by norm_num)

/-- The score form of `dpPartitionEmbeddingAe_scoreSheet_memLp`: for the
manuscript's `s₀ : Score P₀ p` the `L²(P₀)` hypothesis is `s₀.memLp`. -/
theorem dpPartitionEmbeddingAe_scoreSheet_memLp_of_score (P₀ : Measure X) (s₀ : Score P₀ p)
    {d : ℕ} (f : X → Option (Fin d)) :
    MemLp (dpPartitionEmbeddingAe_scoreSheet P₀ s₀.toFun f) 2 P₀ :=
  dpPartitionEmbeddingAe_scoreSheet_memLp P₀ s₀.memLp f

/-- **The vector form of `E_{θ₀}(hᵀs₀ | σ f) = hᵀs_𝒫`.**  Pairing with `h` commutes
with the conditional expectation: `x ↦ ⟪s_𝒫 x, h⟫` is a version of
`P₀[⟪s₀ ·, h⟫ | σ f]`, which is the manuscript's `hᵀ s_{𝒫}` identified with
`E_{θ₀}(hᵀs₀ | σ f)`.

The proof is the library's
`ContinuousLinearMap.comp_condExp_comm` applied to `T = innerSL ℝ h`
(`v ↦ ⟪h, v⟫ = ⟪v, h⟫`, using `real_inner_comm` for the real inner product); the
only hypothesis is the integrability of `s₀`.  Compare
`dpPartitionEmbeddingAe_cellFunction_condExp` (§12), which is the same statement
for the raw cell average, proved from `cellMean_eq_condExp` instead. -/
theorem dpPartitionEmbeddingAe_inner_scoreSheet (P₀ : Measure X) (s₀ : X → E p)
    (hs₀ : Integrable s₀ P₀) {d : ℕ} (f : X → Option (Fin d)) (h : E p) :
    (fun x => ⟪dpPartitionEmbeddingAe_scoreSheet P₀ s₀ f x, h⟫) =ᵐ[P₀]
      fun x => P₀[(fun x => ⟪s₀ x, h⟫) | MeasurableSpace.comap f inferInstance] x := by
  have hcomp := (innerSL ℝ h).comp_condExp_comm
    (m := MeasurableSpace.comap f inferInstance) (μ := P₀) (f := s₀) hs₀
  have hcongr : (fun x => P₀[⇑(innerSL ℝ h) ∘ s₀ | MeasurableSpace.comap f inferInstance] x)
      =ᵐ[P₀] fun x =>
        P₀[(fun x => ⟪s₀ x, h⟫) | MeasurableSpace.comap f inferInstance] x :=
    condExp_congr_ae (Eventually.of_forall fun x =>
      (innerSL_apply_apply ℝ h (s₀ x)).trans (real_inner_comm (s₀ x) h))
  filter_upwards [hcomp, hcongr] with x hx1 hx2
  rw [← hx2, ← hx1, Function.comp_apply]
  exact (real_inner_comm (dpPartitionEmbeddingAe_scoreSheet P₀ s₀ f x) h).symm.trans
    (innerSL_apply_apply ℝ h (dpPartitionEmbeddingAe_scoreSheet P₀ s₀ f x)).symm

/-- **The interface to §12.**  In the `L¹(P₀)` representative of `I_𝒫 (B_𝒫 h)` the
conditional expectation can be replaced by the explicit sheet `hᵀ s_𝒫`:
`(I_𝒫 (B_𝒫 h) : L¹(P₀)) =ᵐ[P₀] (1/2)·⟪s_𝒫 ·, h⟫`.  This is
`dpPartitionEmbeddingAe_coeFn_condExp` (§12) with
`dpPartitionEmbeddingAe_inner_scoreSheet` used to rewrite the conditional
expectation; the factor `1/2` is the one already inside `halfTangentCoordinate`. -/
theorem dpPartitionEmbeddingAe_coeFn_condExp_scoreSheet (P₀ : Measure X)
    [IsProbabilityMeasure P₀] (s₀ : X → E p) (hsi : Integrable s₀ P₀)
    (hcenter : ∫ x, s₀ x ∂P₀ = 0) {d : ℕ} (f : X → Option (Fin d))
    (hf : Measurable f) (hpos : ∀ a, dpPartitionCellMass P₀ f a ≠ 0) (h : E p) :
    ((dpPartitionEmbedding P₀ f hf hpos
        (dpPartitionScoreMap P₀ s₀ hsi hcenter f hf h) : TangentL1 P₀) : Lp ℝ 1 P₀) =ᵐ[P₀]
      fun x => (1 / 2 : ℝ) * ⟪dpPartitionEmbeddingAe_scoreSheet P₀ s₀ f x, h⟫ := by
  filter_upwards [dpPartitionEmbeddingAe_coeFn_condExp P₀ s₀ hsi hcenter f hf hpos h,
    dpPartitionEmbeddingAe_inner_scoreSheet P₀ s₀ hsi f h] with x hx1 hx2
  rw [hx1, hx2]

/-- **The residual is the score direction of `s₀ − s_𝒫`.**  Pointwise almost
everywhere, `E_{θ₀}(hᵀs₀ | σ f) − hᵀs₀ = ⟪s₀ − s_𝒫, h⟫`.  This is
`dpPartitionEmbeddingAe_inner_scoreSheet` rearranged with `inner_sub_left`, and it
is the form in which the `L²` control below applies. -/
theorem dpPartitionEmbeddingAe_inner_sub_scoreSheet (P₀ : Measure X) (s₀ : X → E p)
    (hs₀ : Integrable s₀ P₀) {d : ℕ} (f : X → Option (Fin d)) (h : E p) :
    (fun x => ⟪s₀ x - dpPartitionEmbeddingAe_scoreSheet P₀ s₀ f x, h⟫) =ᵐ[P₀]
      fun x => ⟪s₀ x, h⟫ -
        P₀[(fun x => ⟪s₀ x, h⟫) | MeasurableSpace.comap f inferInstance] x := by
  filter_upwards [dpPartitionEmbeddingAe_inner_scoreSheet P₀ s₀ hs₀ f h] with x hx
  rw [inner_sub_left, hx]

/-- **The `hApprox` quantity in terms of the explicit residual.**  Same statement as
`dpPartitionEmbeddingAe_dist_ambientScoreMap_eq_half_integral` (§12), with the
conditional expectation replaced by the sheet:
`dist (I_𝒫 (B_𝒫 h)) (A h) = ½ ∫ |⟪s₀ − s_𝒫, h⟫| dP₀`.  Only
`abs_sub_comm` is needed, `|·|` being insensitive to the sign convention. -/
theorem dpPartitionEmbeddingAe_dist_ambientScoreMap_eq_half_integral_sub (P₀ : Measure X)
    [IsProbabilityMeasure P₀] (s₀ : X → E p) (hs₀ : Integrable s₀ P₀)
    (hcenter : ∫ x, s₀ x ∂P₀ = 0) {d : ℕ} (f : X → Option (Fin d))
    (hf : Measurable f) (hpos : ∀ a, dpPartitionCellMass P₀ f a ≠ 0) (h : E p) :
    dist (dpPartitionEmbedding P₀ f hf hpos
        (dpPartitionScoreMap P₀ s₀ hs₀ hcenter f hf h))
      (dpAmbientScoreMap P₀ s₀ hs₀ hcenter h) =
      (1 / 2 : ℝ) * ∫ x, |⟪s₀ x - dpPartitionEmbeddingAe_scoreSheet P₀ s₀ f x, h⟫| ∂P₀ := by
  rw [dpPartitionEmbeddingAe_dist_ambientScoreMap_eq_half_integral P₀ s₀ hs₀ hcenter f hf hpos h]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [dpPartitionEmbeddingAe_inner_sub_scoreSheet P₀ s₀ hs₀ f h] with x hx
  rw [hx, abs_sub_comm]

/-- **The `L²(P₀)` score residual `s₀ − s_𝒫`.**  Packaged as an element of
`Lp (E p) 2 P₀`, so that `‖·‖` below is the genuine `L²(P₀)` norm of the manuscript
(no `ℝ≥0∞` bookkeeping at the interface). -/
noncomputable def dpPartitionEmbeddingAe_scoreResidual (P₀ : Measure X) (s₀ : X → E p)
    (hs₀ : MemLp s₀ 2 P₀) {d : ℕ} (f : X → Option (Fin d)) : Lp (E p) 2 P₀ :=
  (hs₀.sub (dpPartitionEmbeddingAe_scoreSheet_memLp P₀ hs₀ f)).toLp
    (fun x => s₀ x - dpPartitionEmbeddingAe_scoreSheet P₀ s₀ f x)

/-- **The score direction `hᵀ(s₀ − s_𝒫)`**, packaged as an element of `Lp ℝ 2 P₀`.
This is the quantity bounded by `c_R ‖s₀ − s_𝒫‖_{L²(P₀)}`. -/
noncomputable def dpPartitionEmbeddingAe_scoreResidualDirection (P₀ : Measure X) (s₀ : X → E p)
    (hs₀ : MemLp s₀ 2 P₀) {d : ℕ} (f : X → Option (Fin d)) (h : E p) : Lp ℝ 2 P₀ :=
  ((hs₀.sub (dpPartitionEmbeddingAe_scoreSheet_memLp P₀ hs₀ f)).inner_const h).toLp
    (fun x => ⟪s₀ x - dpPartitionEmbeddingAe_scoreSheet P₀ s₀ f x, h⟫)

/-- The residual `Lp` element, read back as a function (`s₀ − s_𝒫`). -/
theorem dpPartitionEmbeddingAe_scoreResidual_apply (P₀ : Measure X) (s₀ : X → E p)
    (hs₀ : MemLp s₀ 2 P₀) {d : ℕ} (f : X → Option (Fin d)) :
    dpPartitionEmbeddingAe_scoreResidual P₀ s₀ hs₀ f =ᵐ[P₀]
      fun x => s₀ x - dpPartitionEmbeddingAe_scoreSheet P₀ s₀ f x :=
  (hs₀.sub (dpPartitionEmbeddingAe_scoreSheet_memLp P₀ hs₀ f)).coeFn_toLp

/-- The score-direction `Lp` element, read back as a function. -/
theorem dpPartitionEmbeddingAe_scoreResidualDirection_apply (P₀ : Measure X) (s₀ : X → E p)
    (hs₀ : MemLp s₀ 2 P₀) {d : ℕ} (f : X → Option (Fin d)) (h : E p) :
    dpPartitionEmbeddingAe_scoreResidualDirection P₀ s₀ hs₀ f h =ᵐ[P₀]
      fun x => ⟪s₀ x - dpPartitionEmbeddingAe_scoreSheet P₀ s₀ f x, h⟫ :=
  MemLp.coeFn_toLp (f := fun x => ⟪s₀ x - dpPartitionEmbeddingAe_scoreSheet P₀ s₀ f x, h⟫)
    ((hs₀.sub (dpPartitionEmbeddingAe_scoreSheet_memLp P₀ hs₀ f)).inner_const h)

/-- The `L²(P₀)` norm of the residual equals the `eLpNorm` of `s₀ − s_𝒫`
(`Lp.norm_toLp`). -/
theorem dpPartitionEmbeddingAe_scoreResidual_norm (P₀ : Measure X) (s₀ : X → E p)
    (hs₀ : MemLp s₀ 2 P₀) {d : ℕ} (f : X → Option (Fin d)) :
    ‖dpPartitionEmbeddingAe_scoreResidual P₀ s₀ hs₀ f‖ =
      (eLpNorm (fun x => s₀ x - dpPartitionEmbeddingAe_scoreSheet P₀ s₀ f x) 2 P₀).toReal :=
  Lp.norm_toLp _ _

/-- The `L²(P₀)` norm of the score direction equals the `eLpNorm` of
`⟪s₀ − s_𝒫, ·⟫` (`Lp.norm_toLp`); this is what turns the pointwise inequality
`|⟪v, h⟫| ≤ ‖h‖‖v‖` into an `L²` statement. -/
theorem dpPartitionEmbeddingAe_scoreResidualDirection_norm (P₀ : Measure X) (s₀ : X → E p)
    (hs₀ : MemLp s₀ 2 P₀) {d : ℕ} (f : X → Option (Fin d)) (h : E p) :
    ‖dpPartitionEmbeddingAe_scoreResidualDirection P₀ s₀ hs₀ f h‖ =
      (eLpNorm (fun x => ⟪s₀ x - dpPartitionEmbeddingAe_scoreSheet P₀ s₀ f x, h⟫) 2 P₀).toReal :=
  Lp.norm_toLp _ _

/-- **Window-free pointwise `L²` control, with the constant `‖h‖`.**  For every
`h : E p`, `‖hᵀ(s₀ − s_𝒫)‖_{L²(P₀)} ≤ ‖h‖ · ‖s₀ − s_𝒫‖_{L²(P₀)}`.

This is `|⟪v, h⟫| ≤ ‖v‖‖h‖` (`abs_real_inner_le_norm`) transported to `L²` by
`eLpNorm_le_mul_eLpNorm_of_ae_le_mul` and `Lp.norm_toLp`.  It is the form in which
`‖h‖` enters `δ`; note the inequality is *linear* in `‖h‖`, which is what makes the
window-uniform statement below possible. -/
theorem dpPartitionEmbeddingAe_norm_scoreResidualDirection_le (P₀ : Measure X) {s₀ : X → E p}
    (hs₀ : MemLp s₀ 2 P₀) {d : ℕ} (f : X → Option (Fin d)) (h : E p) :
    ‖dpPartitionEmbeddingAe_scoreResidualDirection P₀ s₀ hs₀ f h‖ ≤
      ‖h‖ * ‖dpPartitionEmbeddingAe_scoreResidual P₀ s₀ hs₀ f‖ := by
  have hgmem : MemLp (fun x => s₀ x - dpPartitionEmbeddingAe_scoreSheet P₀ s₀ f x) 2 P₀ :=
    hs₀.sub (dpPartitionEmbeddingAe_scoreSheet_memLp P₀ hs₀ f)
  have hle : eLpNorm (fun x => ⟪s₀ x - dpPartitionEmbeddingAe_scoreSheet P₀ s₀ f x, h⟫) 2 P₀ ≤
      ENNReal.ofReal ‖h‖ *
        eLpNorm (fun x => s₀ x - dpPartitionEmbeddingAe_scoreSheet P₀ s₀ f x) 2 P₀ := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (p := 2) (c := ‖h‖)
      (μ := P₀) (f := fun x => ⟪s₀ x - dpPartitionEmbeddingAe_scoreSheet P₀ s₀ f x, h⟫)
      (g := fun x => s₀ x - dpPartitionEmbeddingAe_scoreSheet P₀ s₀ f x)
      (hgmem.inner_const h).aestronglyMeasurable ?_
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, mul_comm]
    exact abs_real_inner_le_norm _ _
  rw [dpPartitionEmbeddingAe_scoreResidualDirection_norm,
    dpPartitionEmbeddingAe_scoreResidual_norm]
  calc (eLpNorm (fun x => ⟪s₀ x - dpPartitionEmbeddingAe_scoreSheet P₀ s₀ f x, h⟫) 2 P₀).toReal
      ≤ (ENNReal.ofReal ‖h‖ *
          eLpNorm (fun x => s₀ x - dpPartitionEmbeddingAe_scoreSheet P₀ s₀ f x) 2 P₀).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hgmem.eLpNorm_lt_top.ne) hle
    _ = ‖h‖ *
        (eLpNorm (fun x => s₀ x - dpPartitionEmbeddingAe_scoreSheet P₀ s₀ f x) 2 P₀).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg h)]

/-- **The `L² ⊆ L¹` step, explicitly.**  On a probability space the `L¹(P₀)` norm
of the scalar residual is at most its `L²(P₀)` norm:
`∫ |⟪s₀ − s_𝒫, h⟫| dP₀ ≤ ‖hᵀ(s₀ − s_𝒫)‖_{L²(P₀)}`.

Given by `eLpNorm_le_eLpNorm_of_exponent_le` for `1 ≤ 2` (here `P₀` is a probability
measure, so `μ univ = 1` and the `μ(univ)^(1/p−1/q)` factor is `1`), with
`Ennreal.ofReal (∫|·|) = eLpNorm · 1 P₀` supplied by
`ofReal_integral_norm_eq_lintegral_eNorm` and `eLpNorm_one_eq_lintegral_eNorm`, and
the right-hand `eLpNorm` returned to a genuine `L²` norm by
`Lp.norm_toLp`.  (On `ℝ` the norm is `abs`, so `∫ |·|` and `∫ ‖·‖` agree
definitionally; that is the `congr 1` below.) -/
theorem dpPartitionEmbeddingAe_integral_abs_le_norm_scoreResidualDirection (P₀ : Measure X)
    [IsProbabilityMeasure P₀] {s₀ : X → E p} (hs₀ : MemLp s₀ 2 P₀) {d : ℕ}
    (f : X → Option (Fin d)) (h : E p) :
    ∫ x, |⟪s₀ x - dpPartitionEmbeddingAe_scoreSheet P₀ s₀ f x, h⟫| ∂P₀ ≤
      ‖dpPartitionEmbeddingAe_scoreResidualDirection P₀ s₀ hs₀ f h‖ := by
  have hgmem : MemLp (fun x => s₀ x - dpPartitionEmbeddingAe_scoreSheet P₀ s₀ f x) 2 P₀ :=
    hs₀.sub (dpPartitionEmbeddingAe_scoreSheet_memLp P₀ hs₀ f)
  have hdirmem : MemLp (fun x => ⟪s₀ x - dpPartitionEmbeddingAe_scoreSheet P₀ s₀ f x, h⟫) 2 P₀ :=
    hgmem.inner_const h
  have hint : Integrable
      (fun x => ⟪s₀ x - dpPartitionEmbeddingAe_scoreSheet P₀ s₀ f x, h⟫) P₀ :=
    MemLp.integrable (q := 2) (by norm_num) hdirmem
  have hof : ENNReal.ofReal
        (∫ x, ‖⟪s₀ x - dpPartitionEmbeddingAe_scoreSheet P₀ s₀ f x, h⟫‖ ∂P₀) =
      ∫⁻ x, ‖⟪s₀ x - dpPartitionEmbeddingAe_scoreSheet P₀ s₀ f x, h⟫‖ₑ ∂P₀ :=
    ofReal_integral_norm_eq_lintegral_eNorm hint
  have hpy : ENNReal.ofReal (∫ x, |⟪s₀ x - dpPartitionEmbeddingAe_scoreSheet P₀ s₀ f x, h⟫| ∂P₀) =
      eLpNorm (fun x => ⟪s₀ x - dpPartitionEmbeddingAe_scoreSheet P₀ s₀ f x, h⟫) 1 P₀ := by
    rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable, ← hof]
    congr 1
  have hmono : eLpNorm (fun x => ⟪s₀ x - dpPartitionEmbeddingAe_scoreSheet P₀ s₀ f x, h⟫) 1 P₀ ≤
      eLpNorm (fun x => ⟪s₀ x - dpPartitionEmbeddingAe_scoreSheet P₀ s₀ f x, h⟫) 2 P₀ :=
    eLpNorm_le_eLpNorm_of_exponent_le (p := 1) (q := 2) (by norm_num)
  have hdir : eLpNorm (fun x => ⟪s₀ x - dpPartitionEmbeddingAe_scoreSheet P₀ s₀ f x, h⟫) 2 P₀ =
      ENNReal.ofReal ‖dpPartitionEmbeddingAe_scoreResidualDirection P₀ s₀ hs₀ f h‖ := by
    rw [dpPartitionEmbeddingAe_scoreResidualDirection_norm,
      ENNReal.ofReal_toReal hdirmem.eLpNorm_lt_top.ne]
  have hchain := hpy.le.trans (hmono.trans hdir.le)
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hchain
  rwa [ENNReal.toReal_ofReal (integral_nonneg fun x => abs_nonneg _),
    ENNReal.toReal_ofReal (norm_nonneg _)] at h

/-- **The window radius `c_R`.**  `dpPartitionEmbeddingAe_windowRadius K = sup
{‖h‖ : h ∈ K}`.  Its only input is the set `K`: in particular it mentions **no**
partition (`f`, `d`, the cell masses) and no centre, so it cannot depend on the
partition — that is the "constant independent of `𝒫`" of
`eq:ambient-partition-risk-bound`.  For the manuscript's window `K = R K₀` one
takes `dpPartitionEmbeddingAe_ambientWindowRadius` below.

For an unbounded `K` the value is the junk value of `sSup`, which is why every use
below carries an explicit `BddAbove` hypothesis (see the §13 header). -/
noncomputable def dpPartitionEmbeddingAe_windowRadius (K : Set (E p)) : ℝ :=
  sSup ((fun h : E p => ‖h‖) '' K)

/-- The defining property of `dpPartitionEmbeddingAe_windowRadius`: for a bounded
`K`, every `h ∈ K` satisfies `‖h‖ ≤ c_R`.  (`le_csSup`; `BddAbove` is exactly what
excludes the junk value of `sSup` on an unbounded set.) -/
theorem dpPartitionEmbeddingAe_windowRadius_spec (K : Set (E p))
    (hK : BddAbove ((fun h : E p => ‖h‖) '' K)) {h : E p} (hh : h ∈ K) :
    ‖h‖ ≤ dpPartitionEmbeddingAe_windowRadius K :=
  le_csSup (by simpa using hK) ⟨h, hh, rfl⟩

/-- **The window-uniform `L²` control (main quantitative statement).**  For any set
`K ⊆ E p` with `BddAbove (‖·‖ '' K)`,

`∀ h ∈ K, ‖hᵀ(s₀ − s_𝒫)‖_{L²(P₀)} ≤ c_R · ‖s₀ − s_𝒫‖_{L²(P₀)}`,
`c_R = sup_{h∈K}‖h‖`.

Since `c_R` is `dpPartitionEmbeddingAe_windowRadius K`, a function of `K` alone,
this is *uniform over the window* and its constant is *independent of the
partition*: neither `f` nor `d` nor `hpos` occurs in it.  This is the
`‖hᵀ(s₀ − s_𝒫)‖_{L²} ≤ c_R‖s₀ − s_𝒫‖_{L²}` of
`lem:score-approximating-partitions`. -/
theorem dpPartitionEmbeddingAe_norm_scoreResidualDirection_le_windowRadius (P₀ : Measure X)
    {s₀ : X → E p} (hs₀ : MemLp s₀ 2 P₀) {d : ℕ} (f : X → Option (Fin d))
    (K : Set (E p)) (hK : BddAbove ((fun h : E p => ‖h‖) '' K)) :
    ∀ h ∈ K, ‖dpPartitionEmbeddingAe_scoreResidualDirection P₀ s₀ hs₀ f h‖ ≤
      dpPartitionEmbeddingAe_windowRadius K *
        ‖dpPartitionEmbeddingAe_scoreResidual P₀ s₀ hs₀ f‖ := by
  intro h hh
  exact (dpPartitionEmbeddingAe_norm_scoreResidualDirection_le P₀ hs₀ f h).trans
    (mul_le_mul_of_nonneg_right (dpPartitionEmbeddingAe_windowRadius_spec K hK hh) (norm_nonneg _))

/-- **The concrete window constant `c_R`.**  The value of
`dpPartitionEmbeddingAe_windowRadius` at the assembly's window
`RK₀ = {h : ‖A h‖ ≤ R}`, `A = dpAmbientScoreMap P₀ s₀ …`.  Its argument list
contains `P₀`, `s₀`, the centring and `R` — and **no** partition datum, which is
what makes it a legitimate `c_R` for a bound uniform in `𝒫`. -/
noncomputable def dpPartitionEmbeddingAe_ambientWindowRadius (P₀ : Measure X) (s₀ : X → E p)
    (hs₀ : Integrable s₀ P₀) (hcenter : ∫ x, s₀ x ∂P₀ = 0) (R : ℝ≥0) : ℝ :=
  dpPartitionEmbeddingAe_windowRadius
    {h : E p | ‖dpAmbientScoreMap P₀ s₀ hs₀ hcenter h‖ ≤ (R : ℝ)}

/-- **`hApprox`, closed.**  For `h` in the window `RK₀ = {h : ‖A h‖ ≤ R}`,

`dist (I_𝒫 (B_𝒫 h)) (A h) ≤ (c_R/2) · ‖s₀ − s_𝒫‖_{L²(P₀)}`,

with `c_R = dpPartitionEmbeddingAe_ambientWindowRadius P₀ s₀ hsi hcenter R` — the
`δ = c_R‖s₀ − s_𝒫‖` of `eq:ambient-partition-risk-bound`, and exactly the shape of
the `hApprox` hypothesis of
`dpPartitionProfileConstant_zero_le_ambient_add_modulus`
(`Efficiency/DP/ProjectiveEndpoints.lean`).

Assembly: the identified distance of §12 in its sheet form
(`…_dist_ambientScoreMap_eq_half_integral_sub`), then `½∫|·| ≤ ½‖·‖_{L¹} ≤ ½‖·‖_{L²}`
(`…_integral_abs_le_norm_scoreResidualDirection`) and the window control
(`…_norm_scoreResidualDirection_le_windowRadius`).  The `BddAbove` hypothesis is the
boundedness of the window discussed in the §13 header; it is what legitimises
`c_R` being the supremum.

(`hsi` is redundant with `hs₀` — for a probability measure `MemLp.integrable` turns
one into the other — but is kept explicit because the §12 statements and
`dpAmbientScoreMap` are stated for `Integrable` inputs.) -/
theorem dpPartitionEmbeddingAe_dist_le_windowRadius_mul (P₀ : Measure X) [IsProbabilityMeasure P₀]
    (s₀ : X → E p) (hsi : Integrable s₀ P₀) (hs₀ : MemLp s₀ 2 P₀)
    (hcenter : ∫ x, s₀ x ∂P₀ = 0) {d : ℕ} (f : X → Option (Fin d)) (hf : Measurable f)
    (hpos : ∀ a, dpPartitionCellMass P₀ f a ≠ 0) (R : ℝ≥0)
    (hK : BddAbove ((fun h : E p => ‖h‖) ''
      {h : E p | ‖dpAmbientScoreMap P₀ s₀ hsi hcenter h‖ ≤ (R : ℝ)})) :
    ∀ h : {h : E p // ‖dpAmbientScoreMap P₀ s₀ hsi hcenter h‖ ≤ (R : ℝ)},
      dist (dpPartitionEmbedding P₀ f hf hpos
          (dpPartitionScoreMap P₀ s₀ hsi hcenter f hf h.1))
        (dpAmbientScoreMap P₀ s₀ hsi hcenter h.1) ≤
      (dpPartitionEmbeddingAe_ambientWindowRadius P₀ s₀ hsi hcenter R / 2) *
        ‖dpPartitionEmbeddingAe_scoreResidual P₀ s₀ hs₀ f‖ := by
  intro h
  have hdist := dpPartitionEmbeddingAe_dist_ambientScoreMap_eq_half_integral_sub
    P₀ s₀ hsi hcenter f hf hpos h.1
  have hL1 := dpPartitionEmbeddingAe_integral_abs_le_norm_scoreResidualDirection
    P₀ hs₀ f h.1
  have hL2 := dpPartitionEmbeddingAe_norm_scoreResidualDirection_le_windowRadius
    P₀ hs₀ f {h : E p | ‖dpAmbientScoreMap P₀ s₀ hsi hcenter h‖ ≤ (R : ℝ)} hK h.1 h.2
  calc dist (dpPartitionEmbedding P₀ f hf hpos
          (dpPartitionScoreMap P₀ s₀ hsi hcenter f hf h.1))
        (dpAmbientScoreMap P₀ s₀ hsi hcenter h.1)
      = (1 / 2 : ℝ) * ∫ x, |⟪s₀ x - dpPartitionEmbeddingAe_scoreSheet P₀ s₀ f x, h.1⟫| ∂P₀ :=
        hdist
    _ ≤ (1 / 2 : ℝ) * ‖dpPartitionEmbeddingAe_scoreResidualDirection P₀ s₀ hs₀ f h.1‖ :=
        mul_le_mul_of_nonneg_left hL1 (by norm_num)
    _ ≤ (1 / 2 : ℝ) * (dpPartitionEmbeddingAe_windowRadius
          {h : E p | ‖dpAmbientScoreMap P₀ s₀ hsi hcenter h‖ ≤ (R : ℝ)} *
          ‖dpPartitionEmbeddingAe_scoreResidual P₀ s₀ hs₀ f‖) :=
        mul_le_mul_of_nonneg_left hL2 (by norm_num)
    _ = (dpPartitionEmbeddingAe_ambientWindowRadius P₀ s₀ hsi hcenter R / 2) *
        ‖dpPartitionEmbeddingAe_scoreResidual P₀ s₀ hs₀ f‖ := by
        rw [dpPartitionEmbeddingAe_ambientWindowRadius]; ring

end Step6

/-! ## §13b the explicit constant `C₀ · R`

§13 controls the score residual by `c_R := sup_{h∈RK₀}‖h‖`, at the price of
assuming the *window* `RK₀ = {h : ‖A h‖ ≤ R}` bounded for each `R` (`hK`).  That
hypothesis is not free at `R = 0`, where `RK₀ = ker A` need not be bounded at all:
the `sSup` then takes its junk value and carries no information.

This section replaces it by the manuscript's `C₀ = sup_{‖A u‖ ≤ 1}‖u‖`
(`dpPartitionEmbeddingAe_scoreWindowRadius`), whose boundedness is a **single**,
`R`-independent hypothesis.  From it:

* `‖u‖ ≤ C₀ · ‖A u‖` (`…_norm_le_scoreWindowRadius_mul`), whose proof *derives*
  injectivity of `A` from the boundedness of the unit ball
  (`…_eq_zero_of_norm_apply_eq_zero`: boundedness forbids a kernel, since a kernel
  direction would put the whole line `ℝ • u` inside the unit ball), rather than
  assuming it;
* the ball inclusion `{u : ‖A u‖ ≤ R} ⊆ {u : ‖u‖ ≤ C₀ · R}`
  (`…_scoreBall_subset_euclideanBall`), the analogue of
  `limsup_windowSup_le_of_subset`'s window transfer; consequently the per-`R`
  hypothesis `hK` of §13 is itself a *consequence* of `hBdd`
  (`…_bddAbove_window_of_bddAbove_unitBall`), so the explicit route is strictly
  stronger: same compactness input, weaker form, explicit constant;
* the `hApprox` shape `dist (I_𝒫 (B_𝒫 h)) (A h) ≤ (C₀·R/2)·‖s₀ − s_𝒫‖_{L²(P₀)}`
  (`…_dist_le_scoreWindowRadius_mul`), **with no `hK`**.

The two routes coexist: §13's `K`-indexed statements remain the general ones (they
apply to an arbitrary window set `K`), while this one is the explicit constant of
`eq:ambient-partition-risk-bound`.  At `R = 0` the explicit form is *correct* —
`A h = 0` forces `∫|⟪s₀ ·, h⟫| = 0`, hence `⟪s₀ − s_𝒫, h⟫ = 0` a.e. and
`dist = 0 = C₀ · 0` — whereas the `sSup` form is vacuous there. -/

section Step7

/-- **The manuscript's `C₀`.**  `dpPartitionEmbeddingAe_scoreWindowRadius P₀ s₀ …`
is `sup_{‖A u‖ ≤ 1}‖u‖`, the radius in `E p` of the unit score ball of
`q₀(h) = ‖A h‖_{E₀}` (`q₀` being `A` read through `dpAmbientScoreMap_norm`).  Its
argument list contains `P₀`, `s₀` and the centring, and **no** partition datum:
this is the `C₀` of `eq:ambient-partition-risk-bound`, and it is finite exactly
when `q₀` dominates the Euclidean norm (`…_norm_le_scoreWindowRadius_mul`). -/
noncomputable def dpPartitionEmbeddingAe_scoreWindowRadius (P₀ : Measure X) (s₀ : X → E p)
    (hs₀ : Integrable s₀ P₀) (hcenter : ∫ x, s₀ x ∂P₀ = 0) : ℝ :=
  sSup ((fun h : E p => ‖h‖) '' {h : E p | ‖dpAmbientScoreMap P₀ s₀ hs₀ hcenter h‖ ≤ 1})

/-- `C₀ ≥ 0`: the origin lies in the unit score ball (`A 0 = 0`). -/
theorem dpPartitionEmbeddingAe_scoreWindowRadius_nonneg (P₀ : Measure X) (s₀ : X → E p)
    (hs₀ : Integrable s₀ P₀) (hcenter : ∫ x, s₀ x ∂P₀ = 0)
    (hBdd : BddAbove ((fun h : E p => ‖h‖)
      '' {h : E p | ‖dpAmbientScoreMap P₀ s₀ hs₀ hcenter h‖ ≤ 1})) :
    0 ≤ dpPartitionEmbeddingAe_scoreWindowRadius P₀ s₀ hs₀ hcenter := by
  have hmem : (0 : E p) ∈ {h : E p | ‖dpAmbientScoreMap P₀ s₀ hs₀ hcenter h‖ ≤ 1} := by
    rw [Set.mem_ofPred_eq, map_zero, norm_zero]
    norm_num
  have h := le_csSup hBdd ⟨(0 : E p), hmem, rfl⟩
  simpa only [dpPartitionEmbeddingAe_scoreWindowRadius, norm_zero] using h

/-- **Boundedness of the unit score ball forces `q₀` to be a norm.**  If `A u = 0`
with `u ≠ 0`, homogeneity (`A (c • u) = c • A u`) puts the whole line `ℝ • u` inside
the unit ball, which cannot be bounded.  So the manuscript's `C₀ < ∞` already
entails that no direction of `E p` is invisible to the score profile: injectivity
is *derived*, not assumed.  In particular at `R = 0` the window
`{h : ‖A h‖ ≤ 0} = ker A` is `{0}`, so the explicit constant is the honest one
there. -/
theorem dpPartitionEmbeddingAe_eq_zero_of_norm_apply_eq_zero (P₀ : Measure X) (s₀ : X → E p)
    (hs₀ : Integrable s₀ P₀) (hcenter : ∫ x, s₀ x ∂P₀ = 0)
    (hBdd : BddAbove ((fun h : E p => ‖h‖)
      '' {h : E p | ‖dpAmbientScoreMap P₀ s₀ hs₀ hcenter h‖ ≤ 1}))
    {u : E p} (hu : ‖dpAmbientScoreMap P₀ s₀ hs₀ hcenter u‖ = 0) : u = 0 := by
  by_contra hne
  have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hne
  obtain ⟨C, hC⟩ := hBdd
  have hC0 : 0 ≤ C := by
    have h := hC ⟨(0 : E p), by
      rw [Set.mem_ofPred_eq, map_zero, norm_zero]
      norm_num, rfl⟩
    simpa using h
  have hbound : ∀ c : ℝ, |c| * ‖u‖ ≤ C := by
    intro c
    have hmem : c • u ∈ {v : E p | ‖dpAmbientScoreMap P₀ s₀ hs₀ hcenter v‖ ≤ 1} := by
      rw [Set.mem_ofPred_eq, map_smul, norm_smul, Real.norm_eq_abs, hu, mul_zero]
      norm_num
    have h := hC ⟨c • u, hmem, rfl⟩
    change ‖c • u‖ ≤ C at h
    rwa [norm_smul, Real.norm_eq_abs] at h
  have hc : 0 < (C + 1) / ‖u‖ := div_pos (by linarith) hpos
  have h1 := hbound ((C + 1) / ‖u‖)
  rw [abs_of_pos hc, div_mul_cancel₀ (C + 1) (ne_of_gt hpos)] at h1
  linarith

/-- **`C₀` dominates the Euclidean norm through `q₀`.**  `‖u‖ ≤ C₀ · ‖A u‖` for
every `u`, on the single hypothesis that the unit score ball is bounded in `E p`.
Injectivity of `A` is deduced from it
(`dpPartitionEmbeddingAe_eq_zero_of_norm_apply_eq_zero`), so the kernel case
`A u = 0` is not excluded but *handled*: it forces `u = 0`. -/
theorem dpPartitionEmbeddingAe_norm_le_scoreWindowRadius_mul (P₀ : Measure X) (s₀ : X → E p)
    (hs₀ : Integrable s₀ P₀) (hcenter : ∫ x, s₀ x ∂P₀ = 0)
    (hBdd : BddAbove ((fun h : E p => ‖h‖)
      '' {h : E p | ‖dpAmbientScoreMap P₀ s₀ hs₀ hcenter h‖ ≤ 1}))
    (u : E p) :
    ‖u‖ ≤ dpPartitionEmbeddingAe_scoreWindowRadius P₀ s₀ hs₀ hcenter *
      ‖dpAmbientScoreMap P₀ s₀ hs₀ hcenter u‖ := by
  by_cases hq : ‖dpAmbientScoreMap P₀ s₀ hs₀ hcenter u‖ = 0
  · rw [hq, mul_zero]
    exact le_of_eq (by
      rw [dpPartitionEmbeddingAe_eq_zero_of_norm_apply_eq_zero P₀ s₀ hs₀ hcenter hBdd hq,
        norm_zero])
  · have hqpos : 0 < ‖dpAmbientScoreMap P₀ s₀ hs₀ hcenter u‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm hq)
    have hmem : (‖dpAmbientScoreMap P₀ s₀ hs₀ hcenter u‖)⁻¹ • u
        ∈ {v : E p | ‖dpAmbientScoreMap P₀ s₀ hs₀ hcenter v‖ ≤ 1} := by
      have h1 : ‖dpAmbientScoreMap P₀ s₀ hs₀ hcenter
          ((‖dpAmbientScoreMap P₀ s₀ hs₀ hcenter u‖)⁻¹ • u)‖ = 1 := by
        rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hqpos),
          inv_mul_cancel₀ hq]
      exact h1.le
    have hle : ‖(‖dpAmbientScoreMap P₀ s₀ hs₀ hcenter u‖)⁻¹ • u‖ ≤
        dpPartitionEmbeddingAe_scoreWindowRadius P₀ s₀ hs₀ hcenter := by
      have h := le_csSup hBdd
        ⟨(‖dpAmbientScoreMap P₀ s₀ hs₀ hcenter u‖)⁻¹ • u, hmem, rfl⟩
      simpa only [dpPartitionEmbeddingAe_scoreWindowRadius] using h
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hqpos)] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hqpos)
    have hleft : ‖dpAmbientScoreMap P₀ s₀ hs₀ hcenter u‖ *
        ((‖dpAmbientScoreMap P₀ s₀ hs₀ hcenter u‖)⁻¹ * ‖u‖) = ‖u‖ := by
      rw [← mul_assoc, mul_inv_cancel₀ hq, one_mul]
    have hright : ‖dpAmbientScoreMap P₀ s₀ hs₀ hcenter u‖ *
        dpPartitionEmbeddingAe_scoreWindowRadius P₀ s₀ hs₀ hcenter =
        dpPartitionEmbeddingAe_scoreWindowRadius P₀ s₀ hs₀ hcenter *
          ‖dpAmbientScoreMap P₀ s₀ hs₀ hcenter u‖ := mul_comm _ _
    rwa [hleft, hright] at hmul

/-- **The window inclusion, explicit constant.**  The score ball of radius `R` is
contained in the Euclidean ball of radius `C₀ · R`.  As in
`scoreBall_subset_euclideanBall`, no sign condition on `R` is needed: the
domination `‖u‖ ≤ C₀ q₀(u)` and `q₀(u) ≤ R` give `‖u‖ ≤ C₀ R` by monotonicity of
multiplication by the nonnegative `C₀`; for `R < 0` the score ball is empty. -/
theorem dpPartitionEmbeddingAe_scoreBall_subset_euclideanBall (P₀ : Measure X) (s₀ : X → E p)
    (hs₀ : Integrable s₀ P₀) (hcenter : ∫ x, s₀ x ∂P₀ = 0)
    (hBdd : BddAbove ((fun h : E p => ‖h‖)
      '' {h : E p | ‖dpAmbientScoreMap P₀ s₀ hs₀ hcenter h‖ ≤ 1})) (R : ℝ) :
    {u : E p | ‖dpAmbientScoreMap P₀ s₀ hs₀ hcenter u‖ ≤ R}
      ⊆ {u : E p | ‖u‖ ≤ dpPartitionEmbeddingAe_scoreWindowRadius P₀ s₀ hs₀ hcenter * R} :=
  fun u hu =>
    (dpPartitionEmbeddingAe_norm_le_scoreWindowRadius_mul P₀ s₀ hs₀ hcenter hBdd u).trans
      (mul_le_mul_of_nonneg_left hu
        (dpPartitionEmbeddingAe_scoreWindowRadius_nonneg P₀ s₀ hs₀ hcenter hBdd))

/-- **The `hK` of §13 is discharged.**  Boundedness of the *unit* score ball alone
makes the `R`-window `{u : ‖A u‖ ≤ R}` bounded, with the explicit bound `C₀ · R`.
So the per-`R` hypotheses `hK` of §13's window-uniform statements are *consequences*
of the single explicit-constant hypothesis `hBdd` — not extra assumptions, and not
independent of it: the two routes differ only in which form of the same
compactness is taken as input. -/
theorem dpPartitionEmbeddingAe_bddAbove_window_of_bddAbove_unitBall
    (P₀ : Measure X) (s₀ : X → E p) (hs₀ : Integrable s₀ P₀)
    (hcenter : ∫ x, s₀ x ∂P₀ = 0)
    (hBdd : BddAbove ((fun h : E p => ‖h‖)
      '' {h : E p | ‖dpAmbientScoreMap P₀ s₀ hs₀ hcenter h‖ ≤ 1})) (R : ℝ≥0) :
    BddAbove ((fun h : E p => ‖h‖)
      '' {h : E p | ‖dpAmbientScoreMap P₀ s₀ hs₀ hcenter h‖ ≤ (R : ℝ)}) :=
  ⟨dpPartitionEmbeddingAe_scoreWindowRadius P₀ s₀ hs₀ hcenter * (R : ℝ),
    fun y hy => by
      obtain ⟨h, hh, rfl⟩ := hy
      exact dpPartitionEmbeddingAe_scoreBall_subset_euclideanBall P₀ s₀ hs₀ hcenter hBdd
        (R : ℝ) hh⟩

/-- **Window-uniform `L²` control with the explicit constant.**  The `R`-window
analogue of `dpPartitionEmbeddingAe_norm_scoreResidualDirection_le_windowRadius`,
with the partition-independent constant `C₀ · R` and **no** separate boundedness
hypothesis on the window: `hBdd` concerns only the unit ball, and the passage to
radius `R` is exactly `dpPartitionEmbeddingAe_scoreBall_subset_euclideanBall`. -/
theorem dpPartitionEmbeddingAe_norm_scoreResidualDirection_le_scoreWindowRadius
    (P₀ : Measure X) {s₀ : X → E p} (hs₀ : MemLp s₀ 2 P₀) {d : ℕ}
    (f : X → Option (Fin d)) (hsi : Integrable s₀ P₀)
    (hcenter : ∫ x, s₀ x ∂P₀ = 0)
    (hBdd : BddAbove ((fun h : E p => ‖h‖)
      '' {h : E p | ‖dpAmbientScoreMap P₀ s₀ hsi hcenter h‖ ≤ 1})) (R : ℝ≥0) :
    ∀ h : {h : E p // ‖dpAmbientScoreMap P₀ s₀ hsi hcenter h‖ ≤ (R : ℝ)},
      ‖dpPartitionEmbeddingAe_scoreResidualDirection P₀ s₀ hs₀ f h.1‖ ≤
        dpPartitionEmbeddingAe_scoreWindowRadius P₀ s₀ hsi hcenter * (R : ℝ) *
          ‖dpPartitionEmbeddingAe_scoreResidual P₀ s₀ hs₀ f‖ := by
  intro h
  have h1 := dpPartitionEmbeddingAe_norm_scoreResidualDirection_le P₀ hs₀ f h.1
  have h2 : ‖h.1‖ ≤ dpPartitionEmbeddingAe_scoreWindowRadius P₀ s₀ hsi hcenter * (R : ℝ) :=
    dpPartitionEmbeddingAe_scoreBall_subset_euclideanBall P₀ s₀ hsi hcenter hBdd (R : ℝ) h.2
  calc ‖dpPartitionEmbeddingAe_scoreResidualDirection P₀ s₀ hs₀ f h.1‖
      ≤ ‖h.1‖ * ‖dpPartitionEmbeddingAe_scoreResidual P₀ s₀ hs₀ f‖ := h1
    _ ≤ (dpPartitionEmbeddingAe_scoreWindowRadius P₀ s₀ hsi hcenter * (R : ℝ)) *
        ‖dpPartitionEmbeddingAe_scoreResidual P₀ s₀ hs₀ f‖ :=
        mul_le_mul_of_nonneg_right h2 (norm_nonneg _)

/-- **`hApprox`, closed with the explicit constant.**  For `h` in the window
`RK₀ = {h : ‖A h‖ ≤ R}`,

`dist (I_𝒫 (B_𝒫 h)) (A h) ≤ (C₀·R/2) · ‖s₀ − s_𝒫‖_{L²(P₀)}`,

`C₀ = dpPartitionEmbeddingAe_scoreWindowRadius P₀ s₀ hsi hcenter` being the
manuscript's `sup_{q₀ ≤ 1}‖·‖₂` and `s_𝒫 = dpPartitionEmbeddingAe_scoreSheet`.
This is `δ = c_R‖s₀ − s_𝒫‖_{L²(P₀)}` of `eq:ambient-partition-risk-bound` with
`c_R = C₀ · R` **explicit**, and it is the same `hApprox` shape as
`dpPartitionEmbeddingAe_dist_le_windowRadius_mul`, but the hypothesis `hK` on the
window is gone: `hBdd` is the single, `R`-independent boundedness of the *unit*
score ball, and the window boundedness is *derived* from it
(`dpPartitionEmbeddingAe_scoreBall_subset_euclideanBall`).

Assembly: the sheet form of the identified distance of §12
(`…_dist_ambientScoreMap_eq_half_integral_sub`), then the explicit
`½∫|·| ≤ ½‖·‖_{L¹} ≤ ½‖·‖_{L²}` step
(`…_integral_abs_le_norm_scoreResidualDirection`) and the explicit-constant window
control (`…_norm_scoreResidualDirection_le_scoreWindowRadius`). -/
theorem dpPartitionEmbeddingAe_dist_le_scoreWindowRadius_mul (P₀ : Measure X)
    [IsProbabilityMeasure P₀] (s₀ : X → E p) (hsi : Integrable s₀ P₀) (hs₀ : MemLp s₀ 2 P₀)
    (hcenter : ∫ x, s₀ x ∂P₀ = 0) {d : ℕ} (f : X → Option (Fin d)) (hf : Measurable f)
    (hpos : ∀ a, dpPartitionCellMass P₀ f a ≠ 0) (R : ℝ≥0)
    (hBdd : BddAbove ((fun h : E p => ‖h‖)
      '' {h : E p | ‖dpAmbientScoreMap P₀ s₀ hsi hcenter h‖ ≤ 1})) :
    ∀ h : {h : E p // ‖dpAmbientScoreMap P₀ s₀ hsi hcenter h‖ ≤ (R : ℝ)},
      dist (dpPartitionEmbedding P₀ f hf hpos
          (dpPartitionScoreMap P₀ s₀ hsi hcenter f hf h.1))
        (dpAmbientScoreMap P₀ s₀ hsi hcenter h.1) ≤
      (dpPartitionEmbeddingAe_scoreWindowRadius P₀ s₀ hsi hcenter * (R : ℝ) / 2) *
        ‖dpPartitionEmbeddingAe_scoreResidual P₀ s₀ hs₀ f‖ := by
  intro h
  have hdist := dpPartitionEmbeddingAe_dist_ambientScoreMap_eq_half_integral_sub
    P₀ s₀ hsi hcenter f hf hpos h.1
  have hL1 := dpPartitionEmbeddingAe_integral_abs_le_norm_scoreResidualDirection
    P₀ hs₀ f h.1
  have hL2 := dpPartitionEmbeddingAe_norm_scoreResidualDirection_le_scoreWindowRadius
    P₀ hs₀ f hsi hcenter hBdd R h
  calc dist (dpPartitionEmbedding P₀ f hf hpos
          (dpPartitionScoreMap P₀ s₀ hsi hcenter f hf h.1))
        (dpAmbientScoreMap P₀ s₀ hsi hcenter h.1)
      = (1 / 2 : ℝ) * ∫ x, |⟪s₀ x - dpPartitionEmbeddingAe_scoreSheet P₀ s₀ f x, h.1⟫| ∂P₀ :=
        hdist
    _ ≤ (1 / 2 : ℝ) * ‖dpPartitionEmbeddingAe_scoreResidualDirection P₀ s₀ hs₀ f h.1‖ :=
        mul_le_mul_of_nonneg_left hL1 (by norm_num)
    _ ≤ (1 / 2 : ℝ) * (dpPartitionEmbeddingAe_scoreWindowRadius P₀ s₀ hsi hcenter * (R : ℝ) *
          ‖dpPartitionEmbeddingAe_scoreResidual P₀ s₀ hs₀ f‖) :=
        mul_le_mul_of_nonneg_left hL2 (by norm_num)
    _ = (dpPartitionEmbeddingAe_scoreWindowRadius P₀ s₀ hsi hcenter * (R : ℝ) / 2) *
        ‖dpPartitionEmbeddingAe_scoreResidual P₀ s₀ hs₀ f‖ := by ring

/-- Fisher positivity implies the local identifiability required by
`ass:local-identifiability`: a zero half-L¹ score direction vanishes almost
everywhere, hence has zero Fisher quadratic form. -/
theorem dpAmbientScoreMap_injective_of_fisher_pos (P : Measure X) [IsProbabilityMeasure P]
    (s : Score P p) (hI : PositiveDefinite (fisherInformation s)) :
    Function.Injective (dpAmbientScoreMap P s.toFun
      (s.memLp.integrable (by norm_num)) s.centered) := by
  apply (LinearMap.ker_eq_bot).mp
  apply LinearMap.ker_eq_bot'.mpr
  intro h hh
  by_contra hne
  have hn := congrArg norm hh
  change ‖dpAmbientScoreMap P s.toFun (s.memLp.integrable (by norm_num)) s.centered h‖ =
    ‖(0 : TangentL1 P)‖ at hn
  rw [dpAmbientScoreMap_norm, norm_zero] at hn
  have hi : (∫ x, |⟪s.toFun x, h⟫| ∂P) = 0 := by
    unfold ambientNorm at hn
    linarith
  have hz : (fun x => ⟪s.toFun x, h⟫) =ᵐ[P] 0 := by
    have ha := (integral_eq_zero_iff_of_nonneg (fun x => abs_nonneg ⟪s.toFun x, h⟫)
      ((s.memLp.integrable (by norm_num)).inner_const h).abs).mp hi
    filter_upwards [ha] with x hx
    exact abs_eq_zero.mp hx
  have hz' := (fisherInformation_quadratic_eq_zero_iff s h).mpr hz
  exact (ne_of_gt (hI.2 h hne)) hz'

/-- Every original score-norm window is compact under local identifiability.
No boundedness or window compactness certificate is supplied separately. -/
theorem dpAmbientScoreMap_isCompact_ball (P : Measure X) (s : X → E p)
    (hs : Integrable s P) (hc : ∫ x, s x ∂P = 0)
    (hA : Function.Injective (dpAmbientScoreMap P s hs hc)) (R : ℝ) :
    IsCompact {h | ‖dpAmbientScoreMap P s hs hc h‖ ≤ R} := by
  let A := dpAmbientScoreMap P s hs hc
  obtain ⟨K, _, hK⟩ := A.toLinearMap.injective_iff_antilipschitz.mp hA
  apply Metric.isCompact_of_isClosed_isBounded
  · exact isClosed_le A.continuous.norm continuous_const
  · have hb := hK.isBounded_preimage
      (Metric.isBounded_closedBall (x := (0 : TangentL1 P)) (r := R))
    change Bornology.IsBounded {h : E p | dist (A h) 0 ≤ R} at hb
    simpa only [dist_zero_right] using hb

/-- The DQM/Fisher version of the manuscript's compact score balls,
including zero-dimensional parameter spaces and radius zero. -/
theorem dpAmbientScoreMap_isCompact_ball_of_fisher_pos (P : Measure X) [IsProbabilityMeasure P]
    (s : Score P p) (hI : PositiveDefinite (fisherInformation s)) (R : ℝ) :
    IsCompact {h | ‖dpAmbientScoreMap P s.toFun
      (s.memLp.integrable (by norm_num)) s.centered h‖ ≤ R} :=
  dpAmbientScoreMap_isCompact_ball P s.toFun (s.memLp.integrable (by norm_num)) s.centered
    (dpAmbientScoreMap_injective_of_fisher_pos P s hI) R

/-- The `C₀` boundedness certificate follows from original local
identifiability; it is not an extra regularity assumption. -/
theorem dpAmbientScoreMap_bddAbove_unitBall (P : Measure X) (s : X → E p)
    (hs : Integrable s P) (hc : ∫ x, s x ∂P = 0)
    (hA : Function.Injective (dpAmbientScoreMap P s hs hc)) :
    BddAbove ((fun h : E p => ‖h‖) '' {h | ‖dpAmbientScoreMap P s hs hc h‖ ≤ 1}) :=
  ((dpAmbientScoreMap_isCompact_ball P s hs hc hA 1).image continuous_norm).bddAbove

end Step7

end FormalDP
