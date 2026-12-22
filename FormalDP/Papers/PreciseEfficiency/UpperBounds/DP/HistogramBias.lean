import FormalDP.Statistics.Experiments.FinitePartition
import FormalDP.Statistics.Experiments.RefiningPartition
import FormalDP.Statistics.DensityModels.TangentL1
import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.HistogramInput

/-!
# Papers / PreciseEfficiency / UpperBounds / DP / HistogramBias

The finite-histogram bias bound `eq:ambient-histogram-bias` of
`lem:ambient-kernel-implementation` appears in the paragraph
“Histogram approximation and concentration”.

For a measurable finite partition `f : X → Option (Fin d)`, the center law
`P₀`, the perturbed law `Pθ = P_{θ₀+h/τ}`, the center score `s₀ : X → E p` and
the input scale `γ`, the file formalizes

  `‖E_{θ₀+h/τ} H_{n,m} − A h‖_{E₀} ≤ b_{n,m,R}`,
  `b_{n,m,R} = (C₀ R / 2) · [a_m + ω (C₀ R / τ)]`,

where `A h = x ↦ ⟪s₀(x), h⟫` is the ambient score direction, `‖g‖_{E₀} = ½ ∫ |g| dP₀`,
`a_m` is the mean Euclidean deviation of `s₀` from its partition conditional
mean (the center value of the library's `C1DensityScoreModel.partitionResidual`,
see `partitionResidual_eq_partitionScoreDeviation`), and `ω` is an `L¹`-Fréchet
remainder modulus.

## What is proved here

* `integral_histogramInput_iidLaw`: the exact mean of `eq:ambient-histogram-input`
  under the perturbed product law `Pθ^n`, i.e. the first equality of the
  manuscript's conditional-expectation calculation.  It is stated as a pointwise
  identity in the evaluation point `x`, with `histogramMeanFunction` on the right.
* `histogramMeanFunction_eq_tau_mul_condExp`: the manuscript's literal step-1
  form `E_{θ₀+h/τ} H_{n,m} = τ · E_{θ₀}[⟪s₀,t⟫ + r_t ∣ 𝓕_m]`, using the library's
  `finiteCellMean_eq_condExp` for the score and `cellMean_eq_condExp` for the
  scalar remainder.
* `cellMean_inner_add`, `cellMean_inner`, `cellMean_add`, `cellMean_eq_condExp`:
  the cell-mean algebra used by the Fréchet split, and the scalar cell mean's
  identification with the conditional expectation.
* `histogramBias_decomposition`: the **pointwise** identity
  `E_{θ₀+h/τ} H_{n,m} − A h
     = ⟪E_{θ₀}(s₀ ∣ 𝓕_m) − s₀, h⟫ + τ · E_{θ₀}(r_θ ∣ 𝓕_m)`.
  The first factor is written with the library's `finiteCellMean`, which equals
  the conditional expectation by `finiteCellMean_eq_condExp`; the second is the
  scalar cell mean `cellMean`.
* `integral_abs_cellMean_comp_le`: `E₀|E_{θ₀}(r ∣ 𝓕_m)| ≤ E₀|r|`, the
  conditional-expectation contraction used for the remainder term.
* `ambientNorm_histogramBias_le`: the sharp form
  `‖E_{θ₀+h/τ} H_{n,m} − A h‖_{E₀} ≤ (‖h‖/2) · [a_m + ω (‖h‖/τ)]`.
* `ambientHistogramBias_le`: the manuscript's form, with the window profile
  `‖h‖ ≤ C₀ R` supplied through the homogeneous hypothesis
  `∀ u, ‖u‖ ≤ C₀ · q₀(u)` on `q₀(u) = ‖⟪s₀, u⟫‖_{E₀}`.

## The two inputs of the conditional bias interfaces

1. **The cell Fréchet expansion.** The manuscript's central expansion is in
   L¹ of the original dominating measure. The theorems below consume its
   cell-integrated consequence, represented under the center law as
   `hfr : ∀ c, (Pθ (f ⁻¹' {c})).toReal − (P₀ (f ⁻¹' {c})).toReal
       = ∫ x in f ⁻¹' {c}, (⟪s₀ x, t⟫ + r x) ∂P₀`.
   This is the only place where the perturbed law enters; it is not a
   restatement of the bias bound, since the bound is about `‖·‖_{E₀}` while
   `hfr` fixes cell *masses* only.
2. **The remainder modulus `ω`.**  `ω` is passed in as an explicit real
   function together with the estimate `∫ |r| dP₀ ≤ ‖t‖ · ω ‖t‖`, its
   monotonicity and its nonnegativity.
   `HistogramFrechet` constructs both inputs from
   `CentralL1DensityModel.frechet_remainder`: signed cell transfer bounds the
   remainder without dividing by the pointwise center density, and the local
   supremum of normalized remainder norms supplies one monotone modulus.

The final section also selects positive-cell partitions from the central
integrable score alone, with conditional-score L¹ errors tending to zero.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal Topology RealInnerProductSpace

namespace FormalDP

variable {X : Type*} [MeasurableSpace X] {p d n : ℕ}

/-! ## The `E₀` norm and the ambient target -/

/-- The manuscript's `E₀` norm on the tangent space: half the `L¹(P₀)` norm,
`‖g‖_{E₀} = ½ ∫ |g| dP₀`.  Every bound in `eq:ambient-histogram-bias` is measured
in this norm, so the factor `1/2` is kept inside the definition. -/
def ambientNorm (P₀ : Measure X) (g : X → ℝ) : ℝ :=
  (∫ x, |g x| ∂P₀) / 2

/-- The ambient target `A h` of `eq:ambient-histogram-bias`: the center score
direction `x ↦ ⟪s₀(x), h⟫`, as a function of the evaluation point.  The
histogram input is an approximation of this tangent vector. -/
def ambientScoreDirection (s : X → E p) (h : E p) : X → ℝ :=
  fun x => ⟪s x, h⟫

/-- The window profile `q₀(u) = ‖⟪s₀, u⟫‖_{E₀}` of `eq:ambient-histogram-bias`,
written through `ambientScoreDirection` so that the window hypothesis of
`ambientHistogramBias_le` is literally `q₀(h) ≤ R`. -/
def ambientWindowProfile (P₀ : Measure X) (s : X → E p) (u : E p) : ℝ :=
  ambientNorm P₀ (ambientScoreDirection s u)

/-! ## The exact histogram mean

`histogramMeanFunction` is the manuscript's `n γₙ ∑_j (p_{θ,j} − p_j)/p_j · 1_{B_j}`,
read at the evaluation point `x` (so the cell is `f x`).  The first theorem of
this section identifies it with the actual `Pθ^n`-expectation of
`eq:ambient-histogram-input`. -/

/-- The exact mean of `eq:ambient-histogram-input` under `Pθ^n`, as a function of
the evaluation point: `γ n (pθ(f x) − p₀(f x))/p₀(f x)`. -/
def histogramMeanFunction (P₀ Pθ : Measure X) (f : X → Option (Fin d))
    (n : ℕ) (γ : ℝ) : X → ℝ :=
  fun x => γ * (n : ℝ) *
    (((Pθ (f ⁻¹' {f x})).toReal - (P₀ (f ⁻¹' {f x})).toReal) /
      (P₀ (f ⁻¹' {f x})).toReal)

/-- The cell count has expectation `n p` under the product law: `E_{P^n} N_{n,c} = n P(B_c)`.
This is the only place where the product structure of the sample enters. -/
theorem integral_histogramCellCount_iidLaw
    (f : X → Option (Fin d)) (hf : Measurable f)
    {P : Measure X} [IsProbabilityMeasure P] (c : Option (Fin d)) :
    (∫ S : Dataset X n, (histogramCellCount f S c : ℝ) ∂iidLaw P n) =
      (n : ℝ) * (P (f ⁻¹' {c})).toReal := by
  classical
  have hg : Measurable fun x : X => if f x = c then (1 : ℝ) else 0 :=
    Measurable.ite (hf (measurableSet_singleton c)) measurable_const measurable_const
  have hfun : (fun S : Dataset X n => (histogramCellCount f S c : ℝ)) =
      fun S => ∑ i : Fin n, (fun x : X => if f x = c then (1 : ℝ) else 0) (S i) := by
    funext S
    rw [histogramCellCount_coe_eq_sum]
  have hint (i : Fin n) : Integrable
      (fun S : Dataset X n => (fun x : X => if f x = c then (1 : ℝ) else 0) (S i))
      (iidLaw P n) := by
    refine Integrable.of_bound
      ((hg.comp (measurable_pi_apply i)).aestronglyMeasurable) 1 ?_
    filter_upwards with S
    rw [Real.norm_eq_abs]
    by_cases h : f (S i) = c <;> simp [h]
  have hterm (i : Fin n) :
      (∫ S : Dataset X n,
          (fun x : X => if f x = c then (1 : ℝ) else 0) (S i) ∂iidLaw P n) =
        (P (f ⁻¹' {c})).toReal := by
    have hmap := integral_map (μ := iidLaw P n) (φ := fun S : Dataset X n => S i)
      (measurable_pi_apply i).aemeasurable
      (f := fun x : X => if f x = c then (1 : ℝ) else 0)
      (by rw [iidLaw_coordinate]; exact hg.aestronglyMeasurable)
    rw [iidLaw_coordinate] at hmap
    rw [← hmap]
    have hind : (fun y : X => if f y = c then (1 : ℝ) else 0) =
        (f ⁻¹' {c}).indicator (fun _ => (1 : ℝ)) := by
      funext y
      by_cases hy : y ∈ f ⁻¹' {c}
      · rw [Set.mem_preimage, Set.mem_singleton_iff] at hy
        simp [Set.indicator, hy]
      · rw [Set.mem_preimage, Set.mem_singleton_iff] at hy
        simp [Set.indicator, hy]
    rw [hind, integral_indicator (hf (measurableSet_singleton c)), integral_const]
    simp [Measure.real]
  rw [hfun, integral_finsetSum _ (fun i _ => hint i)]
  rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

/-- **Step 1 of `eq:ambient-histogram-bias`.**  The `Pθ^n`-expectation of the finite
histogram input `eq:ambient-histogram-input` is exactly `histogramMeanFunction`:
the cell-wise ratio `(p_{θ,j} − p_j)/p_j` scaled by `γ n`. -/
theorem integral_histogramInput_iidLaw
    (f : X → Option (Fin d)) (hf : Measurable f)
    {P₀ : Measure X} [IsProbabilityMeasure P₀]
    (hpos : ∀ c, P₀ (f ⁻¹' {c}) ≠ 0)
    {Pθ : Measure X} [IsProbabilityMeasure Pθ] (γ : ℝ) (x : X) :
    (∫ S : Dataset X n,
        histogramInput f (fun c => (P₀ (f ⁻¹' {c})).toReal) γ S x ∂iidLaw Pθ n) =
      histogramMeanFunction P₀ Pθ f n γ x := by
  classical
  have hN : Integrable
      (fun S : Dataset X n => (histogramCellCount f S (f x) : ℝ)) (iidLaw Pθ n) := by
    refine Integrable.of_bound
      ((measurable_histogramCellCount_coe f hf (f x)).aestronglyMeasurable) (n : ℝ) ?_
    filter_upwards with S
    have hcard : (Finset.univ.filter fun i : Fin n => f (S i) = f x).card ≤ n := by
      simpa using Finset.card_le_univ (Finset.univ.filter fun i : Fin n => f (S i) = f x)
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    rw [histogramCellCount]
    exact_mod_cast hcard
  have hC : Integrable
      (fun _ : Dataset X n => (n : ℝ) * (P₀ (f ⁻¹' {f x})).toReal) (iidLaw Pθ n) :=
    integrable_const _
  have hpt : ∀ S : Dataset X n,
      histogramInput f (fun c => (P₀ (f ⁻¹' {c})).toReal) γ S x =
        γ * ((P₀ (f ⁻¹' {f x})).toReal)⁻¹ *
          ((histogramCellCount f S (f x) : ℝ) -
            (n : ℝ) * (P₀ (f ⁻¹' {f x})).toReal) := by
    intro S
    simp only [histogramInput, histogramCellProfile]
    ring
  simp only [hpt]
  rw [integral_const_mul, integral_sub hN hC, integral_const,
    integral_histogramCellCount_iidLaw f hf (f x)]
  simp only [probReal_univ, smul_eq_mul]
  rw [histogramMeanFunction]
  have hp : (P₀ (f ⁻¹' {f x})).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨hpos (f x), measure_ne_top _ _⟩
  rw [div_eq_inv_mul]
  ring

/-! ## The scalar cell mean and its algebra -/

/-- The scalar cell mean of a function on a finite partition.  This is the
scalar companion of the library's `finiteCellMean`; it is defined directly rather
than through a one-dimensional Euclidean space so that the remainder term
`E_{θ₀}(r_θ ∣ 𝓕_m)` stays in `ℝ`. -/
def cellMean (P : Measure X) (f : X → Option (Fin d)) (g : X → ℝ)
    (c : Option (Fin d)) : ℝ :=
  (P.real (f ⁻¹' {c}))⁻¹ * ∫ x in f ⁻¹' {c}, g x ∂P

theorem cellMean_add (P : Measure X) (f : X → Option (Fin d)) (g₁ g₂ : X → ℝ)
    (c : Option (Fin d))
    (h₁ : Integrable g₁ (P.restrict (f ⁻¹' {c})))
    (h₂ : Integrable g₂ (P.restrict (f ⁻¹' {c}))) :
    cellMean P f (fun x => g₁ x + g₂ x) c = cellMean P f g₁ c + cellMean P f g₂ c := by
  rw [cellMean, cellMean, cellMean, integral_add h₁ h₂]
  ring

/-- The scalar cell mean sees a constant Euclidean direction through the cell mean
of the vector. -/
theorem cellMean_inner (P : Measure X) (f : X → Option (Fin d)) (u : X → E p)
    (t : E p) (c : Option (Fin d))
    (hu : Integrable u (P.restrict (f ⁻¹' {c}))) :
    cellMean P f (fun x => ⟪u x, t⟫) c = ⟪finiteCellMean P f u c, t⟫ := by
  have hinner : (∫ x in f ⁻¹' {c}, ⟪u x, t⟫ ∂P) =
      ⟪∫ x in f ⁻¹' {c}, u x ∂P, t⟫ := by
    rw [show (fun x : X => ⟪u x, t⟫) = (fun x : X => ⟪t, u x⟫) from
        funext fun x => (real_inner_comm (u x) t).symm,
      integral_inner hu t]
    exact (real_inner_comm t (∫ x in f ⁻¹' {c}, u x ∂P)).symm
  simp only [cellMean, hinner, finiteCellMean, real_inner_smul_left]

/-- The cell-mean split actually used by the Fréchet step:
`E(⟪s₀,t⟫ + r_θ ∣ 𝓕_m) = ⟪E(s₀ ∣ 𝓕_m), t⟫ + E(r_θ ∣ 𝓕_m)` on a cell. -/
theorem cellMean_inner_add (P : Measure X) (f : X → Option (Fin d)) (u : X → E p)
    (g : X → ℝ) (t : E p) (c : Option (Fin d))
    (hu : Integrable u (P.restrict (f ⁻¹' {c})))
    (hg : Integrable g (P.restrict (f ⁻¹' {c}))) :
    cellMean P f (fun x => ⟪u x, t⟫ + g x) c =
      ⟪finiteCellMean P f u c, t⟫ + cellMean P f g c := by
  rw [cellMean_add P f (fun x => ⟪u x, t⟫) g c (hu.inner_const t) hg,
    cellMean_inner P f u t c hu]

/-- A function of the cell label has a bounded cell mean, hence is integrable for
every centre law, with no integrability assumption on the input function. -/
theorem integrable_cellMean_comp (f : X → Option (Fin d)) (hf : Measurable f)
    {P : Measure X} [IsProbabilityMeasure P] (g : X → ℝ) :
    Integrable (fun x => cellMean P f g (f x)) P := by
  refine Integrable.of_bound
    ((measurable_of_finite (cellMean P f g)).comp hf).aestronglyMeasurable
    (∑ c : Option (Fin d), |cellMean P f g c|) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (fun c _ => abs_nonneg (cellMean P f g c))
    (Finset.mem_univ (f x))

/-- The scalar cell mean on a cell is the conditional expectation: the scalar
companion of the library's `finiteCellMean_eq_condExp`, proved by the same
`ae_eq_condExp_of_forall_setIntegral_eq` argument on the finite partition. -/
theorem cellMean_eq_condExp (f : X → Option (Fin d)) (hf : Measurable f)
    {P : Measure X} [IsProbabilityMeasure P]
    (hpos : ∀ c, P (f ⁻¹' {c}) ≠ 0) (g : X → ℝ) (hg : Integrable g P) :
    (fun x => cellMean P f g (f x)) =ᵐ[P]
      P[g | MeasurableSpace.comap f inferInstance] := by
  classical
  have hgm : StronglyMeasurable[MeasurableSpace.comap f inferInstance]
      (fun x => cellMean P f g (f x)) :=
    ((measurable_of_finite (cellMean P f g)).comp
      (measurable_iff_comap_le.mpr le_rfl)).stronglyMeasurable
  have hgi : Integrable (fun x => cellMean P f g (f x)) P := integrable_cellMean_comp f hf g
  have hcell (c : Option (Fin d)) :
      (∫ x in f ⁻¹' {c}, cellMean P f g (f x) ∂P) = ∫ x in f ⁻¹' {c}, g x ∂P := by
    have hne : (P (f ⁻¹' {c})).toReal ≠ 0 :=
      ENNReal.toReal_ne_zero.mpr ⟨hpos c, measure_ne_top _ _⟩
    have he : (∫ x in f ⁻¹' {c}, cellMean P f g (f x) ∂P) =
        ∫ _x in f ⁻¹' {c}, cellMean P f g c ∂P := by
      apply setIntegral_congr_fun (hf (measurableSet_singleton c))
      intro x hx
      simp only [show f x = c from hx]
    rw [he, integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ,
      cellMean, Measure.real]
    field_simp
  apply ae_eq_condExp_of_forall_setIntegral_eq hf.comap_le hg
  · intro B _ _; exact hgi.integrableOn
  · intro B hB _
    obtain ⟨D, _, rfl⟩ := hB
    rw [setIntegral_finite_fibers f hf _ hgi, setIntegral_finite_fibers f hf g hg]
    exact Finset.sum_congr rfl fun c _ => hcell c
  · exact hgm.aestronglyMeasurable

/-- **Conditional-expectation contraction.**  The `L¹(P₀)` norm of the cell mean of
an integrable function is at most that of the function itself:
`E₀|E_{θ₀}(r ∣ 𝓕_m)| ≤ E₀|r|`.  This is the second term of the Fréchet split. -/
theorem integral_abs_cellMean_comp_le
    (f : X → Option (Fin d)) (hf : Measurable f)
    {P : Measure X} [IsProbabilityMeasure P]
    (hpos : ∀ c, P (f ⁻¹' {c}) ≠ 0) (r : X → ℝ) (hr : Integrable r P) :
    (∫ x, |cellMean P f r (f x)| ∂P) ≤ ∫ x, |r x| ∂P := by
  classical
  rw [integral_comp_finite_fibers (P := P) f hf (fun c => |cellMean P f r c|)]
  have hsplit := setIntegral_finite_fibers f hf (fun x => |r x|) hr.norm Set.univ
  simp only [Set.preimage_univ, setIntegral_univ, Set.mem_univ, Finset.filter_true] at hsplit
  rw [hsplit]
  refine Finset.sum_le_sum fun c _ => ?_
  have hp : 0 < (P (f ⁻¹' {c})).toReal :=
    ENNReal.toReal_pos (hpos c) (measure_ne_top _ _)
  have hcell : |cellMean P f r c| * (P (f ⁻¹' {c})).toReal =
      |∫ x in f ⁻¹' {c}, r x ∂P| := by
    rw [cellMean, Measure.real, abs_mul, abs_of_pos (inv_pos.mpr hp)]
    field_simp
  rw [hcell]
  exact abs_integral_le_integral_abs

/-! ## Step 2–3: the Fréchet split and `a_m` -/

/-- `a_m` of `eq:ambient-histogram-bias`: the mean Euclidean deviation of the
center score from its finite-partition conditional mean,
`a_m = E_{θ₀}‖E_{θ₀}(s₀ ∣ 𝓕_m) − s₀‖₂`.  It is written with the library's
`finiteCellMean`; `partitionScoreDeviation_eq_conditional` identifies it with the
conditional expectation, and `partitionResidual_eq_partitionScoreDeviation`
identifies it with the center value of `C1DensityScoreModel.partitionResidual`. -/
def partitionScoreDeviation (P₀ : Measure X) (s : X → E p)
    (f : X → Option (Fin d)) : ℝ :=
  ∫ x, ‖finiteCellMean P₀ f s (f x) - s x‖ ∂P₀

/-- `a_m` is the conditional-score residual of the manuscript. -/
theorem partitionScoreDeviation_eq_conditional
    (f : X → Option (Fin d)) (hf : Measurable f)
    {P₀ : Measure X} [IsProbabilityMeasure P₀]
    (hpos : ∀ c, P₀ (f ⁻¹' {c}) ≠ 0) (s : X → E p) (hs : Integrable s P₀) :
    partitionScoreDeviation P₀ s f =
      ∫ x, ‖s x - P₀[s | MeasurableSpace.comap f inferInstance] x‖ ∂P₀ := by
  rw [partitionScoreDeviation]
  apply integral_congr_ae
  filter_upwards [finiteCellMean_eq_condExp f hf hpos s hs] with x hx
  rw [hx, norm_sub_rev]

/-- `a_m` is exactly the center-`θ₀` value of the library's
`C1DensityScoreModel.partitionResidual` on the partition `f`.  This is the
connection recorded in the module docstring: the histogram bias consumes the
already-formalized partition residual rather than a new quantity. -/
theorem partitionResidual_eq_partitionScoreDeviation
    {μ : Measure X} {U : Set (E p)} (M : C1DensityScoreModel μ U) (θ₀ : U)
    (f : X → Option (Fin d)) (hf : Measurable f)
    (hp : ∀ c, M.centerLaw θ₀ (f ⁻¹' {c}) ≠ 0) :
    M.partitionResidual (fun c => f ⁻¹' {c})
        (fun c => hf (measurableSet_singleton c)) θ₀ =
      partitionScoreDeviation (M.centerLaw θ₀) (M.score θ₀).toFun f := by
  haveI : IsProbabilityMeasure (M.centerLaw θ₀) := M.probability θ₀
  rw [M.partitionResidual_eq_conditional f hf θ₀ hp,
    partitionScoreDeviation_eq_conditional f hf hp (M.score θ₀).toFun
      ((M.score θ₀).memLp.integrable (by norm_num))]

/-- **Steps 2–3 of `eq:ambient-histogram-bias` (pointwise form).**
Under the cell-integrated `L¹`-Fréchet expansion
`p_{θ,c} − p_{0,c} = ∫_{B_c} (⟪s₀,t⟫ + r)` with `t = h/τ`, the histogram bias
splits into the conditional-score deviation in the direction `h` plus the
scaled conditional remainder:

  `E_{θ₀+h/τ} H_{n,m} − A h
     = ⟪E_{θ₀}(s₀ ∣ 𝓕_m) − s₀, h⟫ + τ · E_{θ₀}(r ∣ 𝓕_m)`.

The first factor is `finiteCellMean P₀ f s (f x)`, which is `E_{θ₀}(s₀ ∣ 𝓕_m)` at
`x` by `finiteCellMean_eq_condExp`; the second is the scalar cell mean.

This is a purely algebraic identity in the cell masses, so it needs neither
measurability of `f` nor positivity of the cells; those enter only the
interpretation of `finiteCellMean`/`cellMean` as conditional expectations. -/
theorem histogramBias_decomposition
    (f : X → Option (Fin d))
    {P₀ : Measure X} [IsProbabilityMeasure P₀]
    {Pθ : Measure X} [IsProbabilityMeasure Pθ]
    (s : X → E p) (hs : Integrable s P₀)
    {τ γ : ℝ} (hγτ : τ = (n : ℝ) * γ)
    {h t : E p} (hht : h = τ • t)
    (r : X → ℝ) (hr : Integrable r P₀)
    (hfr : ∀ c, (Pθ (f ⁻¹' {c})).toReal - (P₀ (f ⁻¹' {c})).toReal =
      ∫ x in f ⁻¹' {c}, (⟪s x, t⟫ + r x) ∂P₀) :
    ∀ x : X, histogramMeanFunction P₀ Pθ f n γ x - ambientScoreDirection s h x =
      ⟪finiteCellMean P₀ f s (f x) - s x, h⟫ + τ * cellMean P₀ f r (f x) := by
  intro x
  have hcm := cellMean_inner_add P₀ f s r t (f x) hs.integrableOn hr.integrableOn
  have hcell : cellMean P₀ f (fun y => ⟪s y, t⟫ + r y) (f x) =
      ((Pθ (f ⁻¹' {f x})).toReal - (P₀ (f ⁻¹' {f x})).toReal) /
        (P₀ (f ⁻¹' {f x})).toReal := by
    rw [cellMean, hfr (f x), Measure.real, div_eq_inv_mul]
  rw [histogramMeanFunction, ambientScoreDirection, ← hcell, hcm, hht,
    inner_smul_right, inner_smul_right, inner_sub_left]
  rw [show γ * (n : ℝ) = τ by rw [mul_comm, ← hγτ]]
  ring

/-- **Step 1 of `eq:ambient-histogram-bias` in the manuscript's conditional form.**
The exact histogram mean is `τₙ` times the conditional expectation of the
perturbation `⟪s₀,t⟫ + r_t` on the partition sigma-algebra:

  `E_{θ₀+h/τ} H_{n,m} = τ · E_{θ₀}[⟪s₀,t⟫ + r_t ∣ 𝓕_m]`  (`t = h/τ`).

The vector part uses the library's `finiteCellMean_eq_condExp`; the scalar
remainder part is `cellMean_eq_condExp`. -/
theorem histogramMeanFunction_eq_tau_mul_condExp
    (f : X → Option (Fin d)) (hf : Measurable f)
    {P₀ : Measure X} [IsProbabilityMeasure P₀] (hpos : ∀ c, P₀ (f ⁻¹' {c}) ≠ 0)
    {Pθ : Measure X} [IsProbabilityMeasure Pθ]
    (s : X → E p) (hs : Integrable s P₀)
    {τ γ : ℝ} (hγτ : τ = (n : ℝ) * γ)
    {t : E p} (r : X → ℝ) (hr : Integrable r P₀)
    (hfr : ∀ c, (Pθ (f ⁻¹' {c})).toReal - (P₀ (f ⁻¹' {c})).toReal =
      ∫ x in f ⁻¹' {c}, (⟪s x, t⟫ + r x) ∂P₀) :
    histogramMeanFunction P₀ Pθ f n γ =ᵐ[P₀]
      fun x => τ * (⟪P₀[s | MeasurableSpace.comap f inferInstance] x, t⟫ +
        P₀[r | MeasurableSpace.comap f inferInstance] x) := by
  have hdec := histogramBias_decomposition (Pθ := Pθ) (h := τ • t) f s hs hγτ rfl r hr hfr
  have hpoint : ∀ x : X, histogramMeanFunction P₀ Pθ f n γ x =
      τ * (⟪finiteCellMean P₀ f s (f x), t⟫ + cellMean P₀ f r (f x)) := by
    intro x
    have hx := hdec x
    rw [ambientScoreDirection, inner_smul_right, inner_smul_right, inner_sub_left] at hx
    linarith
  filter_upwards [finiteCellMean_eq_condExp f hf hpos s hs,
    cellMean_eq_condExp f hf hpos r hr] with x h1 h2
  rw [hpoint x, h1, h2]

/-! ## Steps 4–5: the `E₀` norm bound and the `b_{n,m,R}` assembly -/

/-- **Steps 4–5 of `eq:ambient-histogram-bias`, sharp form.**
For every positive `τ = nγ`, every direction `h = τ · t` with `0 < τ`, and every
remainder `r` satisfying the `L¹` modulus estimate `∫|r| ≤ ‖t‖ ω ‖t‖`,

  `‖E_{θ₀+h/τ} H_{n,m} − A h‖_{E₀} ≤ (‖h‖/2) · [a_m + ω(‖h‖/τ)]`.

No monotonicity or nonnegativity of `ω` is used here; that is only needed to
replace `‖h‖` by the window bound `C₀R` in `ambientHistogramBias_le`. -/
theorem ambientNorm_histogramBias_le
    (f : X → Option (Fin d)) (hf : Measurable f)
    {P₀ : Measure X} [IsProbabilityMeasure P₀]
    (hpos : ∀ c, P₀ (f ⁻¹' {c}) ≠ 0)
    {Pθ : Measure X} [IsProbabilityMeasure Pθ]
    (s : X → E p) (hs : Integrable s P₀)
    {τ γ : ℝ} (hτpos : 0 < τ) (hγτ : τ = (n : ℝ) * γ)
    {h t : E p} (hht : h = τ • t)
    (r : X → ℝ) (hr : Integrable r P₀)
    (hfr : ∀ c, (Pθ (f ⁻¹' {c})).toReal - (P₀ (f ⁻¹' {c})).toReal =
      ∫ x in f ⁻¹' {c}, (⟪s x, t⟫ + r x) ∂P₀)
    (ω : ℝ → ℝ) (hrem : ∫ x, |r x| ∂P₀ ≤ ‖t‖ * ω ‖t‖) :
    ambientNorm P₀
        (fun x => histogramMeanFunction P₀ Pθ f n γ x - ambientScoreDirection s h x) ≤
      (‖h‖ / 2) * (partitionScoreDeviation P₀ s f + ω (‖h‖ / τ)) := by
  classical
  have hdec := histogramBias_decomposition f s hs hγτ hht r hr hfr
  have hIv : Integrable (fun x => ‖finiteCellMean P₀ f s (f x) - s x‖) P₀ :=
    ((finiteCellMean_comp_integrable f hf s).sub hs).norm
  have hIcm : Integrable (fun x => |cellMean P₀ f r (f x)|) P₀ := by
    simpa only [Real.norm_eq_abs] using (integrable_cellMean_comp f hf r).norm
  have hF : Integrable
      (fun x => histogramMeanFunction P₀ Pθ f n γ x - ambientScoreDirection s h x) P₀ := by
    rw [show (fun x => histogramMeanFunction P₀ Pθ f n γ x - ambientScoreDirection s h x) =
        fun x => ⟪finiteCellMean P₀ f s (f x) - s x, h⟫ + τ * cellMean P₀ f r (f x)
        from funext hdec]
    exact (((finiteCellMean_comp_integrable f hf s).sub hs).inner_const h).add
      ((integrable_cellMean_comp f hf r).const_mul τ)
  have hmoment : Integrable
      (fun x => |histogramMeanFunction P₀ Pθ f n γ x - ambientScoreDirection s h x|) P₀ := by
    simpa only [Real.norm_eq_abs] using hF.norm
  have hmajor : Integrable
      (fun x => ‖h‖ * ‖finiteCellMean P₀ f s (f x) - s x‖ +
        τ * |cellMean P₀ f r (f x)|) P₀ :=
    (hIv.const_mul ‖h‖).add (hIcm.const_mul τ)
  have hpoint : ∀ x : X,
      |histogramMeanFunction P₀ Pθ f n γ x - ambientScoreDirection s h x| ≤
        ‖h‖ * ‖finiteCellMean P₀ f s (f x) - s x‖ +
          τ * |cellMean P₀ f r (f x)| := by
    intro x
    have hstep : |⟪finiteCellMean P₀ f s (f x) - s x, h⟫ +
        τ * cellMean P₀ f r (f x)| ≤
        ‖h‖ * ‖finiteCellMean P₀ f s (f x) - s x‖ +
          τ * |cellMean P₀ f r (f x)| := by
      calc |⟪finiteCellMean P₀ f s (f x) - s x, h⟫ + τ * cellMean P₀ f r (f x)|
          ≤ |⟪finiteCellMean P₀ f s (f x) - s x, h⟫| +
              |τ * cellMean P₀ f r (f x)| := abs_add_le _ _
        _ ≤ ‖finiteCellMean P₀ f s (f x) - s x‖ * ‖h‖ +
              τ * |cellMean P₀ f r (f x)| := by
            rw [abs_mul, abs_of_pos hτpos]
            exact add_le_add (abs_real_inner_le_norm _ _) le_rfl
        _ = ‖h‖ * ‖finiteCellMean P₀ f s (f x) - s x‖ +
              τ * |cellMean P₀ f r (f x)| := by rw [mul_comm]
    rw [hdec x]
    exact hstep
  have hchain : (∫ x, |histogramMeanFunction P₀ Pθ f n γ x -
      ambientScoreDirection s h x| ∂P₀) ≤
      ‖h‖ * partitionScoreDeviation P₀ s f + ‖h‖ * ω (‖h‖ / τ) := by
    calc (∫ x, |histogramMeanFunction P₀ Pθ f n γ x -
            ambientScoreDirection s h x| ∂P₀)
        ≤ ∫ x, (‖h‖ * ‖finiteCellMean P₀ f s (f x) - s x‖ +
            τ * |cellMean P₀ f r (f x)|) ∂P₀ :=
          integral_mono hmoment hmajor hpoint
      _ = ‖h‖ * (∫ x, ‖finiteCellMean P₀ f s (f x) - s x‖ ∂P₀) +
            τ * (∫ x, |cellMean P₀ f r (f x)| ∂P₀) := by
          rw [integral_add (hIv.const_mul ‖h‖) (hIcm.const_mul τ),
            integral_const_mul, integral_const_mul]
      _ ≤ ‖h‖ * partitionScoreDeviation P₀ s f +
            τ * (∫ x, |r x| ∂P₀) := by
          refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hτpos.le)
          exact integral_abs_cellMean_comp_le f hf hpos r hr
      _ ≤ ‖h‖ * partitionScoreDeviation P₀ s f + τ * (‖t‖ * ω ‖t‖) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hrem hτpos.le)
      _ = ‖h‖ * partitionScoreDeviation P₀ s f + ‖h‖ * ω (‖h‖ / τ) := by
          have ht : ‖h‖ = τ * ‖t‖ := by
            rw [hht, norm_smul, Real.norm_eq_abs, abs_of_pos hτpos]
          have htt : ‖t‖ = ‖h‖ / τ := by
            rw [ht]
            field_simp
          rw [htt, ← mul_assoc, ← mul_div_assoc,
            mul_div_cancel_left₀ ‖h‖ hτpos.ne']
  rw [ambientNorm]
  calc (∫ x, |histogramMeanFunction P₀ Pθ f n γ x -
        ambientScoreDirection s h x| ∂P₀) / 2
      ≤ (‖h‖ * partitionScoreDeviation P₀ s f + ‖h‖ * ω (‖h‖ / τ)) / 2 :=
        div_le_div_of_nonneg_right hchain (by norm_num)
    _ = (‖h‖ / 2) * (partitionScoreDeviation P₀ s f + ω (‖h‖ / τ)) := by ring

/-- **`eq:ambient-histogram-bias` in the manuscript's form.**
Uniformly over the window `q₀(h) = ‖⟪s₀,h⟫‖_{E₀} ≤ R`, the histogram bias in
`E₀` is at most

  `b_{n,m,R} = (C₀ R / 2) · [a_m + ω (C₀ R / τ)]`,

where `C₀` is supplied through its homogeneous form `∀ u, ‖u‖ ≤ C₀ · q₀(u)`
(the manuscript's `C₀ = sup_{q₀(u) ≤ 1} ‖u‖₂`), and `ω` is assumed monotone and
nonnegative, as a remainder modulus always is. -/
theorem ambientHistogramBias_le
    (f : X → Option (Fin d)) (hf : Measurable f)
    {P₀ : Measure X} [IsProbabilityMeasure P₀]
    (hpos : ∀ c, P₀ (f ⁻¹' {c}) ≠ 0)
    {Pθ : Measure X} [IsProbabilityMeasure Pθ]
    (s : X → E p) (hs : Integrable s P₀)
    {τ γ : ℝ} (hτpos : 0 < τ) (hγτ : τ = (n : ℝ) * γ)
    {h t : E p} (hht : h = τ • t)
    (r : X → ℝ) (hr : Integrable r P₀)
    (hfr : ∀ c, (Pθ (f ⁻¹' {c})).toReal - (P₀ (f ⁻¹' {c})).toReal =
      ∫ x in f ⁻¹' {c}, (⟪s x, t⟫ + r x) ∂P₀)
    (ω : ℝ → ℝ) (hrem : ∫ x, |r x| ∂P₀ ≤ ‖t‖ * ω ‖t‖)
    (hωmono : Monotone ω) (hωnn : ∀ u, 0 ≤ ω u)
    {C₀ R : ℝ} (hC₀nn : 0 ≤ C₀) (hRnn : 0 ≤ R)
    (hC₀ : ∀ u : E p, ‖u‖ ≤ C₀ * ambientWindowProfile P₀ s u)
    (hwin : ambientWindowProfile P₀ s h ≤ R) :
    ambientNorm P₀
        (fun x => histogramMeanFunction P₀ Pθ f n γ x - ambientScoreDirection s h x) ≤
      (C₀ * R / 2) * (partitionScoreDeviation P₀ s f + ω (C₀ * R / τ)) := by
  have hmain := ambientNorm_histogramBias_le f hf hpos s hs hτpos hγτ hht r hr hfr ω hrem
  have ha : 0 ≤ partitionScoreDeviation P₀ s f := by
    rw [partitionScoreDeviation]
    exact integral_nonneg fun x => norm_nonneg _
  have hhR : ‖h‖ ≤ C₀ * R := by
    calc ‖h‖ ≤ C₀ * ambientWindowProfile P₀ s h := hC₀ h
      _ ≤ C₀ * R := mul_le_mul_of_nonneg_left hwin hC₀nn
  have hquot : ‖h‖ / τ ≤ C₀ * R / τ :=
    div_le_div_of_nonneg_right hhR hτpos.le
  have hsum : partitionScoreDeviation P₀ s f + ω (‖h‖ / τ) ≤
      partitionScoreDeviation P₀ s f + ω (C₀ * R / τ) :=
    add_le_add le_rfl (hωmono hquot)
  have hboth : 0 ≤ partitionScoreDeviation P₀ s f + ω (‖h‖ / τ) :=
    add_nonneg ha (hωnn _)
  have hle2 : ‖h‖ / 2 ≤ C₀ * R / 2 := div_le_div_of_nonneg_right hhR (by norm_num)
  calc ambientNorm P₀ (fun x => histogramMeanFunction P₀ Pθ f n γ x -
        ambientScoreDirection s h x)
      ≤ (‖h‖ / 2) * (partitionScoreDeviation P₀ s f + ω (‖h‖ / τ)) := hmain
    _ ≤ (C₀ * R / 2) * (partitionScoreDeviation P₀ s f + ω (C₀ * R / τ)) :=
        mul_le_mul hle2 hsum hboth (by positivity)

end FormalDP

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace BigOperators
namespace FormalDP
namespace CentralL1DensityModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p d : ℕ} {U : Set (E p)}
  (M : CentralL1DensityModel μ U)

/-- Central integrable scores have positive finite histogram partitions with
arbitrarily small conditional-score approximation error. -/
theorem exists_histogramPartition_of_centralL1 {ε : ℝ} (hε : 0 < ε) :
    ∃ (d : ℕ) (f : X → Option (Fin d)), Measurable f ∧
      (∀ c, M.centerLaw (f ⁻¹' {c}) ≠ 0) ∧
      (∃ q : CategoricalParameter d, M.centerLaw.map f = categoricalLaw q) ∧
      partitionScoreDeviation M.centerLaw M.score f < ε := by
  have hs : Integrable M.score M.centerLaw := M.score_integrable.integrable (by norm_num)
  obtain ⟨d, f, hf, hp, he⟩ := exists_option_positive_partition_L1 M.score hs hε
  refine ⟨d, f, hf, hp, exists_option_categoricalParameter_map_eq f hf hp, ?_⟩
  rwa [partitionScoreDeviation_eq_conditional f hf hp M.score hs]

/-- The whole positive-cell partition family is selected before budgets,
windows or kernels. Its histogram score deviations converge to zero. -/
theorem exists_histogramPartition_sequence_of_centralL1 :
    ∃ (d : ℕ → ℕ) (f : ∀ m, X → Option (Fin (d m))),
      (∀ m, Measurable (f m)) ∧ (∀ m c, M.centerLaw (f m ⁻¹' {c}) ≠ 0) ∧
      (∀ m, ∃ q : CategoricalParameter (d m), M.centerLaw.map (f m) = categoricalLaw q) ∧
      Tendsto (fun m => partitionScoreDeviation M.centerLaw M.score (f m)) atTop (𝓝 0) := by
  classical
  choose d f hf hp hq he using fun m : ℕ =>
    M.exists_histogramPartition_of_centralL1 (show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity)
  refine ⟨d, f, hf, hp, hq, squeeze_zero (fun m => ?_) (fun m => (he m).le)
    tendsto_one_div_add_atTop_nhds_zero_nat⟩
  exact integral_nonneg fun x => norm_nonneg _


/-- `lem:ambient-kernel-implementation`: positive finite histogram partitions
chosen before the budgets, windows and kernels refine modulo the center law
and approximate the merely integrable central score in L¹. -/
theorem exists_refining_histogramPartition_sequence_of_centralL1
    [MeasurableSpace.CountablyGenerated X] :
    ∃ (d : ℕ → ℕ) (f : ∀ m, X → Option (Fin (d m))),
      (∀ m, Measurable (f m)) ∧ (∀ m c, M.centerLaw (f m ⁻¹' {c}) ≠ 0) ∧
      (∀ m, ∃ q : CategoricalParameter (d m), M.centerLaw.map (f m) = categoricalLaw q) ∧
      (∀ j k, j ≤ k → ∃ r : Option (Fin (d k)) → Option (Fin (d j)),
        f j =ᵐ[M.centerLaw] r ∘ f k) ∧
      Tendsto (fun m => partitionScoreDeviation M.centerLaw M.score (f m)) atTop (𝓝 0) := by
  obtain ⟨d, f, hf, hp, hr, he⟩ :=
    exists_L1_approximating_positive_refining_partitions (P := M.centerLaw)
  refine ⟨d, f, hf, hp, ?_, hr, ?_⟩
  · intro m
    exact exists_option_categoricalParameter_map_eq (f m) (hf m) (hp m)
  · have hs : Integrable M.score M.centerLaw := M.score_integrable.integrable (by norm_num)
    have h := he p M.score hs
    simpa only [partitionScoreDeviation_eq_conditional (f _) (hf _) (hp _) M.score hs, norm_sub_rev] using h

end CentralL1DensityModel
end FormalDP
end
