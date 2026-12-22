import FormalDP.Papers.PreciseEfficiency.LowerBounds.DP.FrozenComparison
import FormalDP.Statistics.DensityModels.TangentL1

/-!
# Actual iid comparison and tensorized square-root data

The product-reference construction (`iidDensity`, `iidSqrtMap`, `iidTangent`,
`iidComparisonData`) uses a sigma-finite reference measure and preserves the
actual density, law, square root and derivative.

The actual-law bounds `iid_probabilityTV_le_sqrtMap_distance_law`,
`iid_probabilityTV_eventually_le_of_windowRadius` and `frozenProduct_tv_limsup_le`
need no such assumption. They use the shared pairwise probability-density
restriction theorem: two laws admit a common sigma-finite support, their iid
laws are unchanged, and restriction contracts their original L² distance.
Only the one-observation central tangents enter the local comparison; no
neighborhood score family or iid derivative is required.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace FormalDP

variable {X : Type*} [MeasurableSpace X] {d p : ℕ} {μ : Measure X} {U : Set (E p)}

/-! ## The empty product square root -/

/-- The `n = 0` square-root density: the empty product is the constant one.  It is
independent of the comparison data, which is why it is hoisted here. -/
noncomputable def iidSqrtMapZero (μ : Measure X) : Lp ℝ 2 (iidLaw μ 0) :=
  MemLp.toLp (fun _ : Dataset X 0 => (1 : ℝ))
    (by
      haveI : IsProbabilityMeasure (iidLaw μ 0) := by rw [iidLaw_zero]; infer_instance
      exact memLp_const 1)

/-- The empty product square root is the constant one. -/
theorem iidSqrtMapZero_coe (μ : Measure X) :
    iidSqrtMapZero μ =ᵐ[iidLaw μ 0] fun _ => (1 : ℝ) :=
  MemLp.coeFn_toLp (f := fun _ : Dataset X 0 => (1 : ℝ)) (μ := iidLaw μ 0) (p := 2) _

/-- The empty product square root has unit `L²` norm: the reference is a probability. -/
theorem iidSqrtMapZero_inner_self (μ : Measure X) :
    ⟪iidSqrtMapZero μ, iidSqrtMapZero μ⟫ = 1 := by
  haveI : IsProbabilityMeasure (iidLaw μ 0) := by rw [iidLaw_zero]; infer_instance
  rw [L2.inner_def]
  simp only [Real.inner_apply]
  rw [integral_congr_ae (show (fun x => iidSqrtMapZero μ x * iidSqrtMapZero μ x)
      =ᵐ[iidLaw μ 0] fun _ => (1 : ℝ) from by
    filter_upwards [iidSqrtMapZero_coe μ] with x hx
    rw [hx]; norm_num)]
  rw [integral_const, smul_eq_mul, mul_one, Measure.real, measure_univ]
  norm_num

variable [SigmaFinite μ]

/-- The first coordinate of the product splitting at the first factor. -/
theorem piFinSuccAbove_zero_fst (n : ℕ) (S : Dataset X (n + 1)) :
    (⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) 0) S).1 = S 0 := by
  simp [MeasurableEquiv.piFinSuccAbove]

/-- The second coordinate of the product splitting at the first factor. -/
theorem piFinSuccAbove_zero_snd (n : ℕ) (S : Dataset X (n + 1)) :
    (⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) 0) S).2
      = fun i => S i.succ := by
  rw [MeasurableEquiv.piFinSuccAbove_apply]
  rfl

namespace DQMComparisonData

variable {θ₀ : U} (C : DQMComparisonData μ U θ₀)

/-! ## The `n`-fold product density and its square root -/

/-- The `n`-fold product density `∏ i, p_θ(S i)`, against the product reference `μ^⊗n`. -/
def iidDensity (n : ℕ) (θ : U) (S : Dataset X n) : ℝ≥0 := ∏ i, C.density θ (S i)

omit [SigmaFinite μ] in
theorem iidDensity_zero (θ : U) : C.iidDensity 0 θ = fun _ => 1 := by
  funext S
  simp [iidDensity]

/-- The product density is measurable: it is a finite product of the one-observation density
composed with the coordinate maps, which are quasi-measure-preserving for `Measure.pi`. -/
theorem aemeasurable_iidDensity (n : ℕ) (θ : U) :
    AEMeasurable (C.iidDensity n θ) (iidLaw μ n) := by
  show AEMeasurable (fun S : Dataset X n => ∏ i, C.density θ (S i)) (iidLaw μ n)
  rw [show (fun S : Dataset X n => ∏ i, C.density θ (S i))
      = ∏ i : Fin n, (C.density θ ∘ Function.eval i) from by
    funext S
    simp [Finset.prod_apply]]
  exact Finset.aemeasurable_prod Finset.univ fun i _ =>
    (C.measurable_density θ).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => μ) i)

/-- The `n`-fold product square root, at the map layer and total in the parameter.  The
recursion mirrors `DQMDensityModel.iid` (tensor, then transport along
`Measure.pi ≃ᵐ P × P^{⊗n}`), but only `C.sqrtMap` occurs. -/
noncomputable def iidSqrtMap (C : DQMComparisonData μ U θ₀) (n : ℕ) (θ : E p) :
    Lp ℝ 2 (iidLaw μ n) :=
  Nat.rec (fun _ => iidSqrtMapZero μ)
    (fun n step θ => DQMDensityModel.reindexL2
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) 0)
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0)
      (l2Product (C.sqrtMap θ) (step θ)))
    n θ

theorem iidSqrtMap_zero : C.iidSqrtMap 0 = fun _ : E p => iidSqrtMapZero μ := rfl

theorem iidSqrtMap_succ (n : ℕ) :
    C.iidSqrtMap (n + 1) = fun θ : E p => DQMDensityModel.reindexL2
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) 0)
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0)
      (l2Product (C.sqrtMap θ) (C.iidSqrtMap n θ)) := rfl

/-- The product square root is the square root of the product density. -/
theorem iidSqrtMap_eq (n : ℕ) (θ : U) :
    C.iidSqrtMap n θ.val =ᵐ[iidLaw μ n]
      fun S => Real.sqrt (C.iidDensity n θ S : ℝ) := by
  induction n with
  | zero =>
    rw [C.iidSqrtMap_zero]
    filter_upwards [iidSqrtMapZero_coe μ] with S hS
    rw [hS, C.iidDensity_zero θ]
    simp
  | succ n ih =>
    rw [C.iidSqrtMap_succ n]
    have he := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0
    have hq := he.quasiMeasurePreserving
    have hfst : ∀ S : Dataset X (n + 1),
        (⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) 0) S).1 = S 0 :=
      piFinSuccAbove_zero_fst n
    have hsnd : ∀ S : Dataset X (n + 1),
        (⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) 0) S).2
          = fun i => S i.succ :=
      piFinSuccAbove_zero_snd n
    refine (Lp.coeFn_compMeasurePreserving
      (l2Product (C.sqrtMap θ.val) (C.iidSqrtMap n θ.val)) he).trans ?_
    filter_upwards [hq.ae (l2Product_coe (C.sqrtMap θ.val) (C.iidSqrtMap n θ.val)),
      hq.ae ((Measure.quasiMeasurePreserving_fst (μ := μ)
        (ν := iidLaw μ n)).ae (C.sqrtMap_eq θ)),
      hq.ae ((Measure.quasiMeasurePreserving_snd (μ := μ)
        (ν := iidLaw μ n)).ae ih)] with S hprod hsm hsn
    simp only [Function.comp_apply] at hprod hsm hsn ⊢
    rw [hprod, hsm, hsn, hfst S, hsnd S]
    simp only [iidDensity, Fin.prod_univ_succ, NNReal.coe_mul, Real.sqrt_mul,
      NNReal.coe_nonneg]

/-! ## The `n`-fold tangent -/

/-- The `n`-fold tangent, obtained by the map-layer product rule `l2Product_hasFDerivAt`
from the one-observation tangent.  Nothing in the comparison chain consumes it: it exists so
that the tensorized data can fill the `tangent`/`hasFDerivAt` fields. -/
noncomputable def iidTangent (C : DQMComparisonData μ U θ₀) (n : ℕ) :
    E p →L[ℝ] Lp ℝ 2 (iidLaw μ n) :=
  Nat.rec 0
    (fun n step =>
      (DQMDensityModel.reindexL2
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) 0)
        (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0)).comp
        (l2ProductCLM.precompR (E p) (C.sqrtMap θ₀.val) step +
          l2ProductCLM.precompL (E p) C.tangent (C.iidSqrtMap n θ₀.val)))
    n

theorem iidTangent_zero : C.iidTangent 0 = 0 := rfl

theorem iidTangent_succ (n : ℕ) :
    C.iidTangent (n + 1) =
      (DQMDensityModel.reindexL2
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) 0)
        (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0)).comp
        (l2ProductCLM.precompR (E p) (C.sqrtMap θ₀.val) (C.iidTangent n) +
          l2ProductCLM.precompL (E p) C.tangent (C.iidSqrtMap n θ₀.val)) := rfl

/-- The `n`-fold product square root is differentiable at the centre, with the assembled
`iidTangent` as derivative.  This is the map-layer product rule iterated. -/
theorem iidSqrtMap_hasFDerivAt (n : ℕ) :
    HasFDerivAt (C.iidSqrtMap n) (C.iidTangent n) θ₀.val := by
  induction n with
  | zero =>
    rw [C.iidSqrtMap_zero, C.iidTangent_zero]
    exact hasFDerivAt_const _ _
  | succ n ih =>
    rw [C.iidSqrtMap_succ n, C.iidTangent_succ n]
    exact (DQMDensityModel.reindexL2
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) 0)
        (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0)).hasFDerivAt.comp
      θ₀.val (l2Product_hasFDerivAt C.hasFDerivAt ih)

/-! ## The product law identification -/

/-- The product density is a probability density on the product reference: this is
`DQMDensityModel.iid_law` with the model replaced by the comparison data. -/
theorem iidLaw_withDensity (n : ℕ) (θ : U) :
    (iidLaw μ n).withDensity (fun S => C.iidDensity n θ S) = iidLaw (C.law θ) n := by
  induction n with
  | zero =>
    rw [C.iidDensity_zero θ]
    have h1 : (fun _ : Dataset X 0 => ((1 : ℝ≥0) : ℝ≥0∞)) = 1 := by
      funext S
      simp
    rw [h1, withDensity_one]
    simp only [iidLaw_zero]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) 0
    have he := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0
    have hcomp : (fun z : X × Dataset X n =>
          (C.density θ z.1 : ℝ≥0∞) * (C.iidDensity n θ z.2 : ℝ≥0∞)) ∘ ⇑e
        = fun S : Dataset X (n + 1) => (C.iidDensity (n + 1) θ S : ℝ≥0∞) := by
      funext S
      have h1 : (⇑e S).1 = S 0 := piFinSuccAbove_zero_fst n S
      have h2 : (⇑e S).2 = fun i => S i.succ := piFinSuccAbove_zero_snd n S
      simp only [Function.comp_apply, h1, h2, iidDensity, Fin.prod_univ_succ, ENNReal.coe_mul]
    apply e.measurableEmbedding.map_injective
    have hl : ((iidLaw μ (n + 1)).withDensity
          (fun S => (C.iidDensity (n + 1) θ S : ℝ≥0∞))).map e =
        (μ.prod (iidLaw μ n)).withDensity
          (fun z => (C.density θ z.1 : ℝ≥0∞) * (C.iidDensity n θ z.2 : ℝ≥0∞)) := by
      have hpe := (measurePreserving_withDensity_equiv e he
        (fun z : X × Dataset X n =>
          (C.density θ z.1 : ℝ≥0∞) * (C.iidDensity n θ z.2 : ℝ≥0∞))).map_eq
      rwa [hcomp] at hpe
    rw [hl]
    rw [← prod_withDensity₀ (C.measurable_density θ).coe_nnreal_ennreal
      (C.aemeasurable_iidDensity n θ).coe_nnreal_ennreal]
    rw [← C.law_def θ, ih]
    exact (measurePreserving_piFinSuccAbove
      (fun _ : Fin (n + 1) => C.law θ) 0).map_eq.symm

/-! ## The tensorized comparison data -/

/-- **Narrowed tensorization.**  The `n`-fold product of comparison data, on the product
reference `μ^⊗n`.  Everything is built pointwise from `C.density` and `C.sqrtMap`; the
`tangent` field is `iidTangent` (`iidSqrtMap_hasFDerivAt`) and is not consumed by the
comparison chain. -/
noncomputable def iidComparisonData (C : DQMComparisonData μ U θ₀) (n : ℕ) :
    DQMComparisonData (iidLaw μ n) U θ₀ where
  density := fun θ => C.iidDensity n θ
  measurable_density := fun θ => C.aemeasurable_iidDensity n θ
  probability := fun θ => by
    rw [C.iidLaw_withDensity n θ]
    exact iidLaw_isProbability (C.law θ) n
  sqrtMap := C.iidSqrtMap n
  sqrtMap_eq := fun θ => C.iidSqrtMap_eq n θ
  tangent := C.iidTangent n
  hasFDerivAt := C.iidSqrtMap_hasFDerivAt n

@[simp] theorem iidComparisonData_density (n : ℕ) :
    (C.iidComparisonData n).density = fun θ => C.iidDensity n θ := rfl

@[simp] theorem iidComparisonData_sqrtMap (n : ℕ) :
    (C.iidComparisonData n).sqrtMap = C.iidSqrtMap n := rfl

@[simp] theorem iidComparisonData_tangent (n : ℕ) :
    (C.iidComparisonData n).tangent = C.iidTangent n := rfl

@[simp] theorem iidComparisonData_law (n : ℕ) (θ : U) :
    (C.iidComparisonData n).law θ = iidLaw (C.law θ) n := C.iidLaw_withDensity n θ

/-! ## The `√n` estimate -/

omit [SigmaFinite μ] in
/-- The one-observation square-root affinity is nonnegative. -/
theorem sqrtMap_inner_nonneg (D : DQMComparisonData μ U θ₀) (θ η : U) :
    0 ≤ ⟪C.sqrtMap θ.val, D.sqrtMap η.val⟫ := by
  rw [L2.inner_def]
  apply integral_nonneg_of_ae
  filter_upwards [C.sqrtMap_eq θ, D.sqrtMap_eq η] with x hx hy
  rw [hx, hy, Real.inner_apply]
  positivity

/-- The `n`-fold square-root affinity is the `n`-th power of the one-observation affinity.
This is `iid_sqrtDensity_inner` at the level of `DQMComparisonData`. -/
theorem iidSqrtMap_inner (D : DQMComparisonData μ U θ₀) (n : ℕ) (θ η : U) :
    ⟪C.iidSqrtMap n θ.val, D.iidSqrtMap n η.val⟫ =
      ⟪C.sqrtMap θ.val, D.sqrtMap η.val⟫ ^ n := by
  induction n with
  | zero =>
    rw [C.iidSqrtMap_zero, D.iidSqrtMap_zero, pow_zero]
    exact iidSqrtMapZero_inner_self μ
  | succ n ih =>
    rw [C.iidSqrtMap_succ n, D.iidSqrtMap_succ n]
    change ⟪(Lp.compMeasurePreservingₗᵢ ℝ _ _)
      (l2Product (C.sqrtMap θ.val) (C.iidSqrtMap n θ.val)),
      (Lp.compMeasurePreservingₗᵢ ℝ _ _)
      (l2Product (D.sqrtMap η.val) (D.iidSqrtMap n η.val))⟫ = _
    rw [LinearIsometry.inner_map_map, l2Product_inner, ih, pow_succ, mul_comm]

/-- The `n`-fold square root has unit `L²` norm. -/
theorem iidSqrtMap_norm_sq (n : ℕ) (θ : U) : ‖C.iidSqrtMap n θ.val‖ ^ 2 = 1 := by
  rw [← real_inner_self_eq_norm_sq, C.iidSqrtMap_inner C n θ θ, real_inner_self_eq_norm_sq,
    C.sqrtMap_norm_sq θ, one_pow]

theorem iidSqrtMap_norm (n : ℕ) (θ : U) : ‖C.iidSqrtMap n θ.val‖ = 1 := by
  nlinarith [C.iidSqrtMap_norm_sq n θ, norm_nonneg (C.iidSqrtMap n θ.val)]

/-- Squared Hellinger distance of `n` observations is at most `n` times the
single-observation squared distance.  This is `iid_sqrtDensity_distance_sq_le` at the level
of `DQMComparisonData`. -/
theorem iidSqrtMap_distance_sq_le (D : DQMComparisonData μ U θ₀) (n : ℕ) (θ η : U) :
    ‖C.iidSqrtMap n θ.val - D.iidSqrtMap n η.val‖ ^ 2 ≤
      (n : ℝ) * ‖C.sqrtMap θ.val - D.sqrtMap η.val‖ ^ 2 := by
  let a := ⟪C.sqrtMap θ.val, D.sqrtMap η.val⟫
  have ha : 0 ≤ a := C.sqrtMap_inner_nonneg D θ η
  have ha1 : a ≤ 1 := by
    have h := norm_sub_sq_real (C.sqrtMap θ.val) (D.sqrtMap η.val)
    rw [C.sqrtMap_norm_sq θ, D.sqrtMap_norm_sq η] at h
    nlinarith [sq_nonneg ‖C.sqrtMap θ.val - D.sqrtMap η.val‖]
  have hb : ∀ n : ℕ, 1 - a ^ n ≤ (n : ℝ) * (1 - a) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk := mul_le_mul_of_nonneg_left ih ha
      rw [pow_succ, Nat.cast_add, Nat.cast_one]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sq_nonneg (1 - a))]
  rw [norm_sub_sq_real, norm_sub_sq_real, C.iidSqrtMap_norm_sq n θ, D.iidSqrtMap_norm_sq n η,
    C.sqrtMap_norm_sq θ, D.sqrtMap_norm_sq η, C.iidSqrtMap_inner D n θ η]
  nlinarith [hb n]

/-- The non-squared form of the `√n` estimate. -/
theorem iidSqrtMap_distance_le (D : DQMComparisonData μ U θ₀) (n : ℕ) (θ η : U) :
    ‖C.iidSqrtMap n θ.val - D.iidSqrtMap n η.val‖ ≤
      Real.sqrt (n : ℝ) * ‖C.sqrtMap θ.val - D.sqrtMap η.val‖ := by
  have hb := C.iidSqrtMap_distance_sq_le D n θ η
  have hs := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
  have hp : 0 ≤ Real.sqrt (n : ℝ) * ‖C.sqrtMap θ.val - D.sqrtMap η.val‖ := by positivity
  apply (sq_le_sq₀ (norm_nonneg _) hp).mp
  simpa only [mul_pow, hs] using hb

/-- **Product total-variation bound.**  `d_TV(P^{⊗n}, Q^{⊗n}) ≤ √n · ‖√p − √q‖_{L²(μ)}`,
stated on the product law of the tensorized comparison data. -/
theorem iid_probabilityTV_le_sqrtMap_distance (D : DQMComparisonData μ U θ₀) (n : ℕ)
    (θ η : U) :
    probabilityTV ((C.iidComparisonData n).law θ) ((D.iidComparisonData n).law η) ≤
      ENNReal.ofReal (Real.sqrt (n : ℝ) * ‖C.sqrtMap θ.val - D.sqrtMap η.val‖) :=
  (probabilityTV_le_sqrtMap_distance (C.iidComparisonData n) (D.iidComparisonData n) θ η).trans
    (ENNReal.ofReal_le_ofReal (C.iidSqrtMap_distance_le D n θ η))

omit [SigmaFinite μ] in
/-- The same bound on actual product laws, with no sigma-finiteness assumption
on the original reference measure. -/
theorem iid_probabilityTV_le_sqrtMap_distance_law (D : DQMComparisonData μ U θ₀) (n : ℕ)
    (θ η : U) :
    probabilityTV (iidLaw (C.law θ) n) (iidLaw (D.law η) n) ≤
      ENNReal.ofReal (Real.sqrt (n : ℝ) * ‖C.sqrtMap θ.val - D.sqrtMap η.val‖) := by
  exact iid_probabilityTV_withDensity_le_sqrtDensity_distance
    (C.density θ) (D.density η) (C.measurable_density θ) (D.measurable_density η)
    (C.sqrtMap θ.val) (D.sqrtMap η.val) (C.sqrtMap_eq θ) (D.sqrtMap_eq η) n

/-! ## The iid comparison chain, on the narrowed interface -/

omit [SigmaFinite μ] in
/-- Narrowed `iid_probabilityTV_eventually_le_of_commonCenter`: on a radius-`R` root-`n`
window the product experiments are eventually closer than `‖C.tangent − D.tangent‖ R + ε`.
Only the single-point tangents enter. -/
theorem iid_probabilityTV_eventually_le_of_commonCenter (D : DQMComparisonData μ U θ₀)
    (hroot : C.sqrtMap θ₀.val = D.sqrtMap θ₀.val)
    (R : ℝ) (hR : 0 ≤ R) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ θ : U,
      ‖θ.val - θ₀.val‖ ≤ R / Real.sqrt (n : ℝ) →
      probabilityTV (iidLaw (C.law θ) n) (iidLaw (D.law θ) n) ≤
        ENNReal.ofReal (‖C.tangent - D.tangent‖ * R + ε) := by
  have hc : 0 < ε / (R + 1) := div_pos hε (by linarith)
  obtain ⟨δ, hδ, hbound⟩ := Metric.eventually_nhds_iff.mp
    ((C.remainder_isLittleO D hroot).bound hc)
  have hn : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hn.eventually_gt_atTop (R / δ + 1)] with n hn
  have hs : 0 < Real.sqrt (n : ℝ) := by
    have : 0 ≤ R / δ := div_nonneg hR hδ.le
    linarith
  intro θ hθ
  have hd : dist (θ.val - θ₀.val) 0 < δ := by
    rw [dist_zero_right]
    apply hθ.trans_lt
    apply (div_lt_iff₀ hs).mpr
    have := (div_lt_iff₀ hδ).mp (show R / δ < Real.sqrt (n : ℝ) by linarith)
    simpa [mul_comm] using this
  have he := hbound hd
  rw [add_sub_cancel] at he
  have herr : ‖C.sqrtMap θ.val - D.sqrtMap θ.val‖ ≤
      (‖C.tangent - D.tangent‖ + ε / (R + 1)) * ‖θ.val - θ₀.val‖ := by
    calc
      _ ≤ ‖C.sqrtMap θ.val - D.sqrtMap θ.val -
          (C.tangent - D.tangent) (θ.val - θ₀.val)‖ +
          ‖(C.tangent - D.tangent) (θ.val - θ₀.val)‖ := norm_le_norm_sub_add _ _
      _ ≤ ε / (R + 1) * ‖θ.val - θ₀.val‖ +
          ‖C.tangent - D.tangent‖ * ‖θ.val - θ₀.val‖ :=
        add_le_add he ((C.tangent - D.tangent).le_opNorm _)
      _ = _ := by ring
  have hb := C.iid_probabilityTV_le_sqrtMap_distance_law D n θ θ
  apply hb.trans (ENNReal.ofReal_le_ofReal ?_)
  have hcR : ε / (R + 1) * R ≤ ε := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by linarith : 0 < R + 1)).mpr
    nlinarith
  calc
    _ ≤ Real.sqrt (n : ℝ) *
        ((‖C.tangent - D.tangent‖ + ε / (R + 1)) * ‖θ.val - θ₀.val‖) :=
      mul_le_mul_of_nonneg_left herr hs.le
    _ = (‖C.tangent - D.tangent‖ + ε / (R + 1)) *
        (Real.sqrt (n : ℝ) * ‖θ.val - θ₀.val‖) := by ring
    _ ≤ (‖C.tangent - D.tangent‖ + ε / (R + 1)) * R :=
      mul_le_mul_of_nonneg_left
        (by simpa only [mul_comm] using (le_div_iff₀ hs).mp hθ)
        (add_nonneg (norm_nonneg _) hc.le)
    _ ≤ _ := by nlinarith

omit [SigmaFinite μ] in
/-- **Narrowed `iid_probabilityTV_eventually_le_of_windowRadius`.**  If the effective radius
`√n r_n` converges to `A`, then on the `r_n`-window the two `n`-fold product experiments are
eventually closer than `‖C.tangent − D.tangent‖ A + η`. -/
theorem iid_probabilityTV_eventually_le_of_windowRadius (D : DQMComparisonData μ U θ₀)
    (hroot : C.sqrtMap θ₀.val = D.sqrtMap θ₀.val)
    (r : ℕ → ℝ) {A : ℝ} (hA : 0 ≤ A)
    (hr : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * r n) atTop (𝓝 A))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ θ : U, ‖θ.val - θ₀.val‖ ≤ r n →
      probabilityTV (iidLaw (C.law θ) n) (iidLaw (D.law θ) n) ≤
      ENNReal.ofReal (‖C.tangent - D.tangent‖ * A + η) := by
  let B := ‖C.tangent - D.tangent‖
  have hB : 0 ≤ B := norm_nonneg _
  have hB1 : 0 < B + 1 := by linarith
  set R' : ℝ := A + η / (2 * (B + 1)) with hR'_def
  have hR' : 0 ≤ R' := by
    rw [hR'_def]; positivity
  have hR'lt : A < R' := by
    rw [hR'_def]; have : 0 < η / (2 * (B + 1)) := by positivity
    linarith
  have hbase := C.iid_probabilityTV_eventually_le_of_commonCenter D hroot R' hR'
    (η / 2) (half_pos hη)
  have hwin : ∀ᶠ n : ℕ in atTop, Real.sqrt (n : ℝ) * r n < R' :=
    hr.eventually (eventually_lt_nhds hR'lt)
  filter_upwards [hbase, hwin, Filter.eventually_ge_atTop 1] with n hnv hwn hn1
  intro θ hθ
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn1)
  refine (hnv θ ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · rw [le_div_iff₀ hs]
    have h1 : ‖θ.val - θ₀.val‖ * Real.sqrt (n : ℝ) ≤ r n * Real.sqrt (n : ℝ) :=
      mul_le_mul_of_nonneg_right hθ hs.le
    have h2 : r n * Real.sqrt (n : ℝ) < R' := by rw [mul_comm]; exact hwn
    linarith
  · have hkey : B * (η / (2 * (B + 1))) ≤ η / 2 := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (B + 1))]
      nlinarith [hη.le, hB]
    have hfin : B * R' + η / 2 ≤ B * A + η := by
      rw [hR'_def, mul_add]
      linarith
    exact hfin

omit [SigmaFinite μ] in
/-- **Narrowed `frozenProduct_tv_limsup_le`** (`eq:frozen-product-tv-bound`).  The constant
`B * R * √((1+λ)/λ)` depends only on `λ`, `R` and the tangent gap `B`
(`½‖s₀ − s_𝒫‖_{L²(P₀)}` for the frozen tangent), and not on the partition.  The scalar is
named `B` here because `C` denotes the comparison data. -/
theorem frozenProduct_tv_limsup_le (D : DQMComparisonData μ U θ₀)
    (hroot : C.sqrtMap θ₀.val = D.sqrtMap θ₀.val)
    {B : ℝ} (hB : 0 ≤ B) (hgap : ‖C.tangent - D.tangent‖ ≤ B)
    (e δ : ℕ → ℝ) {lam : ℝ} (hlam_pos : 0 < lam)
    (hlam : Tendsto (fun n : ℕ => dpLambda n (e n) (δ n)) atTop (𝓝 lam))
    (R : ℝ) (hR : 0 ≤ R) :
    limsup (fun n : ℕ => ⨆ (θ : U)
        (_ : ‖θ.val - θ₀.val‖ ≤ R * Real.sqrt (dpSigmaSq n (e n) (δ n))),
      probabilityTV (iidLaw (C.law θ) n) (iidLaw (D.law θ) n)) atTop ≤
      ENNReal.ofReal (B * (R * Real.sqrt ((1 + lam) / lam))) := by
  set A : ℝ := R * Real.sqrt ((1 + lam) / lam) with hA_def
  have hA : 0 ≤ A := mul_nonneg hR (Real.sqrt_nonneg _)
  have hsq : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * Real.sqrt (dpSigmaSq n (e n) (δ n)))
      atTop (𝓝 (Real.sqrt ((1 + lam) / lam))) := by
    have hpos : ∀ᶠ n : ℕ in atTop, 0 < dpLambda n (e n) (δ n) :=
      hlam.eventually (eventually_gt_nhds hlam_pos)
    have hlim : Tendsto
        (fun n : ℕ => (1 + dpLambda n (e n) (δ n)) / dpLambda n (e n) (δ n))
        atTop (𝓝 ((1 + lam) / lam)) :=
      (tendsto_const_nhds.add hlam).div hlam (by linarith)
    refine (Real.continuous_sqrt.continuousAt.tendsto.comp hlim).congr' ?_
    filter_upwards [hpos, Filter.eventually_ge_atTop 1] with n hpn hn1
    have hn : 0 < n := hn1
    have hγ : dpGamma (e n) (δ n) ≠ 0 := by
      intro h0
      have hz : dpLambda n (e n) (δ n) = 0 := by simp [dpLambda, h0]
      linarith
    have heq : (n : ℝ) * dpSigmaSq n (e n) (δ n)
        = (1 + dpLambda n (e n) (δ n)) / dpLambda n (e n) (δ n) := by
      rw [dpSigmaSq_eq_one_add_lambda_div hn hγ]
      field_simp
    simp only [Function.comp_apply]
    rw [← Real.sqrt_mul (Nat.cast_nonneg n), heq]
  have hscale : Tendsto
      (fun n : ℕ => Real.sqrt (n : ℝ) * (R * Real.sqrt (dpSigmaSq n (e n) (δ n))))
      atTop (𝓝 A) := by
    rw [hA_def]
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hsq.const_mul R
  rw [Filter.limsup_le_iff]
  intro y hy
  by_cases hy_top : y = ⊤
  · filter_upwards with n
    rw [hy_top]
    exact lt_of_le_of_lt
      (iSup_le fun θ => iSup_le fun _ => probabilityTV_le_one _ _) ENNReal.one_lt_top
  · have hlt : B * A < y.toReal := by
      have h := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hy_top).mpr hy
      rwa [ENNReal.toReal_ofReal (mul_nonneg hB hA)] at h
    set η : ℝ := (y.toReal - B * A) / 2 with hη_def
    have hη : 0 < η := by rw [hη_def]; linarith
    have hypos : 0 < y.toReal := by rw [hη_def] at hη; nlinarith
    have hb := C.iid_probabilityTV_eventually_le_of_windowRadius D hroot
      (fun n : ℕ => R * Real.sqrt (dpSigmaSq n (e n) (δ n))) hA hscale hη
    filter_upwards [hb] with n hn
    have hbnd : ‖C.tangent - D.tangent‖ * A + η < y.toReal := by
      have hDA : ‖C.tangent - D.tangent‖ * A ≤ B * A :=
        mul_le_mul_of_nonneg_right hgap hA
      rw [hη_def] at hη ⊢
      linarith
    calc (⨆ (θ : U) (_ : ‖θ.val - θ₀.val‖ ≤ R * Real.sqrt (dpSigmaSq n (e n) (δ n))),
          probabilityTV (iidLaw (C.law θ) n) (iidLaw (D.law θ) n))
        ≤ ENNReal.ofReal (‖C.tangent - D.tangent‖ * A + η) :=
          iSup_le fun θ => iSup_le fun hθ => hn θ hθ
      _ < ENNReal.ofReal y.toReal := (ENNReal.ofReal_lt_ofReal_iff hypos).mpr hbnd
      _ = y := ENNReal.ofReal_toReal hy_top

end DQMComparisonData

end FormalDP

/-! ## The partition-free frozen-product bound

`frozenProduct_tv_limsup_le` above is stated for arbitrary comparison data `C`, `D` with the
tangent gap supplied as a hypothesis.  Specialising `C` to the model's own comparison data and
`D` to its frozen version turns that hypothesis into the proved operator-norm bound
`DQMDensityModel.frozenComparison_derivative_sub_frozenTangent_opNorm_le`
(`FrozenComparison.lean`), and the scalar `B` becomes `½‖s₀ − s_𝒫‖_{L²(P₀)}`.  The result is
`eq:frozen-product-tv-bound` in the form

  `limsup_n sup_{h ∈ R K₀} d_TV(P^{⊗n}, P̄_{𝒫}^{⊗n}) ≤ C_{λ,R} ‖s₀ − s_𝒫‖_{L²(P₀)}`,

with the explicit, partition-free constant `C_{λ,R} = ½ · R · √((1+λ)/λ)`.  All the dependence
on the partition sits in the score norm on the right, exactly as in the manuscript; `hroot` is
discharged by `frozenComparisonData_sqrtMap_center` and no reference-measure hypothesis
remains.

`frozenIID_halfTangentCoordinate_dist_zero_le` records how the right-hand side relates to the
library's half-`L¹` convention: no parallel half-norm is introduced — `halfTangentCoordinate`
is reused verbatim, and its distance to the origin is at most the `L²(P₀)` norm. -/

namespace FormalDP

variable {X : Type*} [MeasurableSpace X] {d p : ℕ} {μ : Measure X} {U : Set (E p)}

/-- **Half-`L¹` alignment, reusing `halfTangentCoordinate` as is.**  For a centred
`L²(ν)` direction `u`, the `halfTangentCoordinate` distance to the origin is
`(∫ x, ‖u x‖ ∂ν)/2` (`halfTangentCoordinate_dist`, i.e. `TangentL1.halfNorm`), and it is at
most the `L²(ν)` norm `√(∫ x, u x ^ 2 ∂ν)`.  Applied to the score-residual slices
`u = ⟪s₀ − s_𝒫, h⟫` this is the only bridge used towards
`Statistics/DensityModels/TangentL1.lean`; no parallel half-norm is defined anywhere. -/
theorem frozenIID_halfTangentCoordinate_dist_zero_le {ν : Measure X} [IsProbabilityMeasure ν]
    (u : X → ℝ) (hu : Integrable u ν) (hum : ∫ x, u x ∂ν = 0) (hu2 : MemLp u 2 ν) :
    dist (halfTangentCoordinate u hu hum)
        (halfTangentCoordinate (fun _ : X => (0 : ℝ)) (integrable_const 0) (by simp)) ≤
      Real.sqrt (∫ x, u x ^ 2 ∂ν) := by
  rw [halfTangentCoordinate_dist]
  simp only [sub_zero]
  have ha : 0 ≤ ∫ x, ‖u x‖ ∂ν := integral_nonneg fun x => norm_nonneg _
  have hsq : (∫ x, ‖u x‖ ∂ν) ^ 2 ≤ ∫ x, u x ^ 2 ∂ν := by
    have h := sq_integral_le_integral_sq (μ := ν) hu2.norm
    simpa only [Real.norm_eq_abs, sq_abs] using h
  have hle : ∫ x, ‖u x‖ ∂ν ≤ Real.sqrt (∫ x, u x ^ 2 ∂ν) := by
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq ha] at h
  linarith

namespace CentralDQMDensityModel

variable (M : CentralDQMDensityModel μ U)

/-- **`eq:frozen-product-tv-bound`, with the partition only on the right-hand side.**  Taking
`C = DQMComparisonData.ofCentralModel M` and `D = M.frozenComparisonData f hf hpos` in
`frozenProduct_tv_limsup_le`, the `hgap` hypothesis is discharged by the proved operator-norm
bound and the constant `B` becomes `½‖s₀ − s_𝒫‖_{L²(P₀)}`.  Hence

  `limsup_n sup_{h ∈ R K₀} d_TV(P^{⊗n}, P̄_{𝒫}^{⊗n}) ≤ (½‖s₀ − s_𝒫‖_{L²(P₀)}) · R√((1+λ)/λ)`,

i.e. `C_{λ,R} = ½R√((1+λ)/λ)` is independent of the partition `f`, and the whole partition
dependence is the `L²(P₀)` score norm.  No `hroot` or common-reference hypothesis appears:
the frozen data's central square root is the model's own (`frozenComparisonData_sqrtMap_center`). -/
theorem frozenIID_frozenProduct_tv_limsup_le_scoreResidual
    (f : X → Option (Fin d)) (hf : Measurable f)
    (hpos : ∀ a ∈ Set.range f, M.frozenCellMass f M.centerPoint a ≠ 0)
    (e δ : ℕ → ℝ) {lam : ℝ} (hlam_pos : 0 < lam)
    (hlam : Tendsto (fun n : ℕ => dpLambda n (e n) (δ n)) atTop (𝓝 lam))
    (R : ℝ) (hR : 0 ≤ R) :
    limsup (fun n : ℕ => ⨆ (θ : U)
        (_ : ‖θ.val - M.center‖ ≤ R * Real.sqrt (dpSigmaSq n (e n) (δ n))),
      probabilityTV (iidLaw ((DQMComparisonData.ofCentralModel M).law θ) n)
        (iidLaw ((M.frozenComparisonData f hf hpos).law θ) n)) atTop ≤
      ENNReal.ofReal ((1 / 2) * Real.sqrt (∫ x, ‖M.score.toFun x
          - M.scoreCellMean f (f x)‖ ^ 2
          ∂(μ.withDensity fun x => (M.density M.center x : ENNReal)))
        * (R * Real.sqrt ((1 + lam) / lam))) := by
  set S : ℝ := Real.sqrt (∫ x, ‖M.score.toFun x - M.scoreCellMean f (f x)‖ ^ 2
    ∂(μ.withDensity fun x => (M.density M.center x : ENNReal))) with hS_def
  have hS : 0 ≤ S := by rw [hS_def]; exact Real.sqrt_nonneg _
  have hroot : (DQMComparisonData.ofCentralModel M).sqrtMap M.center
      = (M.frozenComparisonData f hf hpos).sqrtMap M.center :=
    (M.frozenComparisonData_sqrtMap_center f hf hpos).symm
  have hgap : ‖(DQMComparisonData.ofCentralModel M).tangent
      - (M.frozenComparisonData f hf hpos).tangent‖ ≤ (1 / 2) * S := by
    rw [M.tangent_gap_eq f hf hpos, hS_def]
    exact M.frozenComparison_derivative_sub_frozenTangent_opNorm_le f hf
  have hmain := DQMComparisonData.frozenProduct_tv_limsup_le
    (DQMComparisonData.ofCentralModel M) (M.frozenComparisonData f hf hpos)
    hroot (B := (1 / 2) * S) (mul_nonneg (by norm_num) hS) hgap e δ hlam_pos hlam R hR
  simpa only [hS_def] using hmain

end CentralDQMDensityModel

namespace DQMDensityModel

variable [SigmaFinite μ] (M : DQMDensityModel μ U)

/-- **`eq:frozen-product-tv-bound`, with the partition only on the right-hand side.**  Taking
`C = DQMComparisonData.ofModel M θ₀` and `D = M.frozenComparisonData f hf θ₀ hpos` in
`frozenProduct_tv_limsup_le`, the `hgap` hypothesis is discharged by the proved operator-norm
bound and the constant `B` becomes `½‖s₀ − s_𝒫‖_{L²(P₀)}`.  Hence

  `limsup_n sup_{h ∈ R K₀} d_TV(P^{⊗n}, P̄_{𝒫}^{⊗n}) ≤ (½‖s₀ − s_𝒫‖_{L²(P₀)}) · R√((1+λ)/λ)`,

i.e. `C_{λ,R} = ½R√((1+λ)/λ)` is independent of the partition `f`, and the whole partition
dependence is the `L²(P₀)` score norm.  No `hroot` or common-reference hypothesis appears:
the frozen data's central square root is the model's own (`frozenComparisonData_sqrtMap_center`). -/
theorem frozenIID_frozenProduct_tv_limsup_le_scoreResidual
    (f : X → Option (Fin d)) (hf : Measurable f) (θ₀ : U)
    (hpos : ∀ a ∈ Set.range f, M.frozenCellMass f θ₀ a ≠ 0)
    (e δ : ℕ → ℝ) {lam : ℝ} (hlam_pos : 0 < lam)
    (hlam : Tendsto (fun n : ℕ => dpLambda n (e n) (δ n)) atTop (𝓝 lam))
    (R : ℝ) (hR : 0 ≤ R) :
    limsup (fun n : ℕ => ⨆ (θ : U)
        (_ : ‖θ.val - θ₀.val‖ ≤ R * Real.sqrt (dpSigmaSq n (e n) (δ n))),
      probabilityTV (iidLaw ((DQMComparisonData.ofModel M θ₀).law θ) n)
        (iidLaw ((M.frozenComparisonData f hf θ₀ hpos).law θ) n)) atTop ≤
      ENNReal.ofReal ((1 / 2) * Real.sqrt (∫ x, ‖(M.score θ₀).toFun x
          - M.scoreCellMean f θ₀ (f x)‖ ^ 2
          ∂(μ.withDensity fun x => (M.density θ₀.val x : ENNReal)))
        * (R * Real.sqrt ((1 + lam) / lam))) := by
  exact CentralDQMDensityModel.frozenIID_frozenProduct_tv_limsup_le_scoreResidual
    (M := M.toCentralDQM θ₀) (f := f) (hf := hf) (hpos := hpos) (e := e) (δ := δ) (lam := lam)
    (hlam_pos := hlam_pos) (hlam := hlam) (R := R) (hR := hR)

end DQMDensityModel

end FormalDP
