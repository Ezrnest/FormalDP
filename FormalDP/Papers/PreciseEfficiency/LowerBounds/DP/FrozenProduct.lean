import FormalDP.Statistics.DQM.Markov
import FormalDP.Statistics.Experiments.FinitePartition
import FormalDP.Statistics.DQM.Comparison.HellingerComparison
import FormalDP.Probability.IID
import FormalDP.Papers.PreciseEfficiency.Setup.DPScales
import FormalDP.Papers.PreciseEfficiency.Setup.DPScaleLimits

/-!
# Frozen partitions and product-experiment transfer

Formalizes `lem:frozen-product-transfer` of the transition-regime supplement.
For a fixed finite partition `𝒫` with cells `B_a = f ⁻¹' {a}` the manuscript's
frozen model `eq:frozen-conditional-model` is

  `P̄_{θ,𝒫} = ∑_a P_θ(B_a) P_{θ₀}(· | B_a)`,

which is exactly the original experiment released through the
parameter-independent Markov kernel `T_𝒫` that records the cell and then draws
afresh inside it.  Consequently `P̄_{θ,𝒫} = P_θ T_𝒫`, and DQM is preserved:
`frozenDQM` below is an honest `DQMDensityModel` for the frozen family, obtained
from `DQMDensityModel.finiteObserved` (record the cell) followed by
`DQMDensityModel.kernelOutput` (redraw inside the cell).

The score of the frozen family at the centre is the cell-mean score
`s_𝒫 = E_{θ₀}(s₀ | 𝒫)`, represented here as `partitionScore`, together with the
cell-mean formula `partitionScore_eq_cellMean`.  The first stage of the
manuscript's identification, namely that the *categorical* score pulls back to
`s_𝒫` under `f`, is `cellScore_comp_eq_partitionScore`
(`DQMDensityModel.finiteObserved_score_conditional`).  The second stage --
redrawing inside a cell leaves the score unchanged, because the cell is
recovered from the redrawn observation -- is *not* delivered here; see the scope
note below.

The second half of the lemma is the product-experiment comparison.  The
common-reference second-order square-root bound is
`sqrtDensity_diff_uniform_directions` (the `H(P_{θ₀+t}, P̄_{θ₀+t,𝒫}) ≤
½‖tᵀ(s₀ − s_𝒫)‖ + o(‖t‖)` step, expressed as an `L²` square-root bound, which is
equivalent since `H² = 2 − 2⟪√p, √q⟫`), and `frozenProduct_tv_limsup_le` turns it
into the `limsup` bound using the existing iid square-root interface
(`DQMDensityModel.iid_probabilityTV_eventually_le_of_commonCenter`, i.e. the
manuscript's `H(P^{⊗n}, Q^{⊗n}) ≤ √n H(P,Q)` together with `d_TV ≤ H`) and the
scale identity `n σ_n² = (1+λ_n)/λ_n`.

## Scope note (what is and is not proved here)

`frozenProduct_tv_limsup_le` is the *common-reference* transfer theorem: it
assumes `hroot` (the two families have the same central square root) and `hgap`
(their tangent operator norms differ by at most `C`).  Both are exactly the two
manuscript inputs, but neither is discharged for the pair
`(M, M.frozenDQM hf Q)`, because a `DQMDensityModel` carries its own reference
measure as part of the type while `derivative` lands in `Lp ℝ 2` of *that*
reference: the true model lives over `μ` and the frozen model produced by
`kernelOutput` lives over `frozenLaw μ.toFinite μ f Q` (`frozenDQM_law`).  The
manuscript avoids this because it densitizes both families with respect to
`P_{θ₀}`, which is legitimate precisely because the frozen model reproduces the
centre law (`frozenLaw_self`: `P̄_{θ₀,𝒫} = P_{θ₀}`).  Closing the gap therefore
needs the frozen family re-expressed as a `DQMDensityModel` over a shared
reference (the `σ(f)`-conditional expectation of the likelihood ratio, which is
an `L²` orthogonal projection) together with the second-stage score
identification; neither exists in the library today.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace FormalDP

variable {X : Type*} [MeasurableSpace X] {d p : ℕ}

/-! ## The frozen law and its redraw kernel -/

/-- The Markov kernel `T_𝒫` of `lem:frozen-product-transfer`: record the cell of
the current observation, then draw a fresh observation from the conditional law
attached to that cell. -/
def cellRedrawKernel (f : X → Option (Fin d)) (hf : Measurable f)
    (Q : Option (Fin d) → Measure X) : Kernel X X :=
  cellKernel Q ∘ₖ Kernel.deterministic f hf

/-- The redraw kernel does exactly what its name says: the output law depends on
the input only through its cell. -/
theorem cellRedrawKernel_apply (f : X → Option (Fin d)) (hf : Measurable f)
    (Q : Option (Fin d) → Measure X) (x : X) :
    cellRedrawKernel f hf Q x = Q (f x) := by
  rw [cellRedrawKernel, Kernel.comp_apply, Kernel.deterministic_apply]
  ext B hB
  rw [Measure.bind_apply hB (cellKernel Q).aemeasurable, lintegral_dirac]
  rfl

/-- `eq:frozen-conditional-model`: the frozen model `∑_a P(B_a) Q_a`, written as
the joint law "record the cell, then redraw inside it" followed by projection.
The second argument records the centre at which the conditional laws were frozen
and does not enter the definition; it is kept so that call sites read like the
manuscript's `P̄_{θ,𝒫}`. -/
def frozenLaw (P P₀ : Measure X) (f : X → Option (Fin d))
    (Q : Option (Fin d) → Measure X) : Measure X :=
  ((P.map f) ⊗ₘ cellKernel Q).map Prod.snd

/-- The frozen law is `P T_𝒫`: release `P` through the redraw kernel. -/
theorem frozenLaw_eq_comp (P P₀ : Measure X) (f : X → Option (Fin d))
    (Q : Option (Fin d) → Measure X) [∀ a, IsProbabilityMeasure (Q a)] :
    frozenLaw P P₀ f Q = cellKernel Q ∘ₘ (P.map f) :=
  Measure.snd_compProd (P.map f) (cellKernel Q)

/-- The frozen law is the law obtained by releasing `P` through the redraw
kernel, i.e. `P̄_{θ,𝒫} = P_θ T_𝒫`. -/
theorem frozenLaw_eq_bind (P P₀ : Measure X) (f : X → Option (Fin d)) (hf : Measurable f)
    (Q : Option (Fin d) → Measure X) [∀ a, IsProbabilityMeasure (Q a)] :
    frozenLaw P P₀ f Q = P.bind (cellRedrawKernel f hf Q) := by
  ext B hB
  rw [frozenLaw_eq_comp P P₀ f Q, Measure.bind_apply hB (cellKernel Q).aemeasurable,
    Measure.bind_apply hB (cellRedrawKernel f hf Q).aemeasurable]
  have hcoe : (fun x => cellRedrawKernel f hf Q x B) = fun x => Q (f x) B := by
    funext x
    rw [cellRedrawKernel_apply]
  rw [hcoe]
  exact lintegral_map ((cellKernel Q).measurable_coe hB) hf

/-- Unfolding `∑_a P(B_a) Q_a`. -/
theorem frozenLaw_apply (P P₀ : Measure X) (f : X → Option (Fin d))
    (Q : Option (Fin d) → Measure X) [∀ a, IsProbabilityMeasure (Q a)]
    (B : Set X) (hB : MeasurableSet B) :
    frozenLaw P P₀ f Q B = ∑ a, (P.map f) {a} * Q a B := by
  rw [frozenLaw_eq_comp P P₀ f Q, Measure.bind_apply hB (cellKernel Q).aemeasurable,
    lintegral_fintype]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

/-- Freezing at the centre with its own conditional laws reproduces the centre
law, so `P̄_{θ₀,𝒫} = P_{θ₀}`.  Positive cells make the conditional laws genuine
probability laws. -/
theorem frozenLaw_self {P₀ : Measure X} [IsProbabilityMeasure P₀]
    (f : X → Option (Fin d)) (hf : Measurable f)
    (hp : ∀ a, P₀ (f ⁻¹' {a}) ≠ 0) :
    frozenLaw P₀ P₀ f (fun a => P₀[|f ⁻¹' {a}]) = P₀ := by
  haveI : ∀ a, IsProbabilityMeasure (P₀[|f ⁻¹' {a}]) := fun a =>
    cond_isProbabilityMeasure (μ := P₀) (s := f ⁻¹' {a}) (hp a)
  exact (frozenLaw_eq_comp P₀ P₀ f (fun a => P₀[|f ⁻¹' {a}])).trans
    (cellKernel_conditional_mix P₀ f hf)

/-- For a probability reference `μ`, the finite reference `μ.toFinite` is `μ`, so
the frozen law does not depend on which of the two is written. -/
theorem frozenLaw_toFinite_eq_self {μ : Measure X} [IsProbabilityMeasure μ]
    (f : X → Option (Fin d)) (Q : Option (Fin d) → Measure X) :
    frozenLaw μ.toFinite μ f Q = frozenLaw μ μ f Q := by
  rw [frozenLaw, frozenLaw, MeasureTheory.toFinite_eq_self]

/-- The redraw kernel is Markov whenever its cell laws are probability laws. -/
theorem cellRedrawKernel_isMarkov (f : X → Option (Fin d)) (hf : Measurable f)
    (Q : Option (Fin d) → Measure X) [∀ a, IsProbabilityMeasure (Q a)] :
    IsMarkovKernel (cellRedrawKernel f hf Q) := by
  rw [cellRedrawKernel]
  infer_instance

/-- The frozen law is a probability law when both inputs are. -/
theorem frozenLaw_isProbability {P P₀ : Measure X} [IsProbabilityMeasure P]
    (f : X → Option (Fin d)) (hf : Measurable f)
    (Q : Option (Fin d) → Measure X) [∀ a, IsProbabilityMeasure (Q a)] :
    IsProbabilityMeasure (frozenLaw P P₀ f Q) := by
  rw [frozenLaw_eq_comp P P₀ f Q]
  haveI : IsMarkovKernel (cellKernel Q) := cellKernel_isMarkov Q
  haveI : IsProbabilityMeasure (P.map f) := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  infer_instance

/-! ## The frozen model is a DQM model

`frozenDQM` is `M.finiteObserved` (record the cell) followed by
`kernelOutput` (redraw inside the recorded cell).  This is literally the
manuscript's "DQM is preserved by the Markov kernel `T_𝒫`". -/

namespace DQMDensityModel

variable {μ : Measure X} [SigmaFinite μ] [NeZero μ] {U : Set (E p)}

/-- The frozen finite-partition model of `eq:frozen-conditional-model`, as an
honest `DQMDensityModel` on the frozen reference `∑_a μ(B_a') Q_a`. -/
def frozenDQM (M : DQMDensityModel μ U) {f : X → Option (Fin d)} (hf : Measurable f)
    (Q : Option (Fin d) → Measure X) [∀ a, IsProbabilityMeasure (Q a)]
    [IsProbabilityMeasure (μ.toFinite.map f)] :
    DQMDensityModel (frozenLaw μ.toFinite μ f Q) U :=
  (M.finiteObserved hf).kernelOutput (cellKernel Q)

/-- The frozen model realizes the frozen law at every parameter. -/
theorem frozenDQM_law (M : DQMDensityModel μ U) {f : X → Option (Fin d)}
    (hf : Measurable f) (Q : Option (Fin d) → Measure X) [∀ a, IsProbabilityMeasure (Q a)]
    [IsProbabilityMeasure (μ.toFinite.map f)] (θ : U) :
    (frozenLaw μ.toFinite μ f Q).withDensity
        (fun y => ((M.frozenDQM hf Q).density θ.val y : ENNReal)) =
      frozenLaw (μ.withDensity (fun x => (M.density θ.val x : ENNReal))) μ f Q := by
  change ((μ.toFinite.map f ⊗ₘ cellKernel Q).map Prod.snd).withDensity
      (fun y => (((M.finiteObserved hf).kernelOutput (cellKernel Q)).density θ.val y : ENNReal)) =
    ((μ.withDensity (fun x => (M.density θ.val x : ENNReal))).map f ⊗ₘ cellKernel Q).map Prod.snd
  rw [DQMDensityModel.kernelOutput_law (M.finiteObserved hf) (cellKernel Q) θ,
    M.finiteObserved_law hf θ]
  exact (Measure.snd_compProd _ _).symm

/-- DQM at `θ₀` is preserved by freezing: the manuscript's "DQM after
freezing". -/
theorem frozen_isDQM (M : DQMDensityModel μ U) {f : X → Option (Fin d)}
    (hf : Measurable f) (Q : Option (Fin d) → Measure X) [∀ a, IsProbabilityMeasure (Q a)]
    [IsProbabilityMeasure (μ.toFinite.map f)] (θ₀ : U) :
    HasFDerivAt (M.frozenDQM hf Q).sqrtDensityMap ((M.frozenDQM hf Q).derivative θ₀) θ₀.val :=
  (M.frozenDQM hf Q).dqm θ₀

/-! ### The frozen score `s_𝒫 = E_{θ₀}(s₀ | 𝒫)` -/

/-- `s_𝒫 = E_{θ₀}(s₀ | 𝒫)` of `eq:frozen-conditional-model`, realized as the
conditional score on the partition σ-algebra `σ(f)`. -/
def partitionScore (M : DQMDensityModel μ U) {f : X → Option (Fin d)} (hf : Measurable f)
    (θ₀ : U) :
    Score (μ.withDensity (fun x => (M.density θ₀.val x : ENNReal))) p :=
  conditionalScore (M.score θ₀) hf.comap_le

/-- The frozen score is the actual cell mean of the original score, which is the
manuscript's formula for `s_𝒫`.  Null cells are excluded by the hypothesis, as
in `finiteCellMean_eq_condExp`. -/
theorem partitionScore_eq_cellMean (M : DQMDensityModel μ U) {f : X → Option (Fin d)}
    (hf : Measurable f) (θ₀ : U)
    (hp : ∀ a, (μ.withDensity (fun x => (M.density θ₀.val x : ENNReal))) (f ⁻¹' {a}) ≠ 0) :
    (M.partitionScore hf θ₀).toFun =ᵐ[μ.withDensity (fun x => (M.density θ₀.val x : ENNReal))]
      fun x => finiteCellMean (μ.withDensity (fun x => (M.density θ₀.val x : ENNReal))) f
        (M.score θ₀).toFun (f x) :=
  (finiteCellMean_eq_condExp f hf hp (M.score θ₀).toFun
    ((M.score θ₀).memLp.integrable (by norm_num))).symm

/-- First stage of the score identification: the *categorical* score of the cell
experiment pulls back to `s_𝒫` under `f`. -/
theorem cellScore_comp_eq_partitionScore (M : DQMDensityModel μ U) {f : X → Option (Fin d)}
    (hf : Measurable f) (θ₀ : U) :
    (fun x => ((M.finiteObserved hf).score θ₀).toFun (f x)) =ᵐ[
      μ.withDensity (fun x => (M.density θ₀.val x : ENNReal))]
      (M.partitionScore hf θ₀).toFun :=
  M.finiteObserved_score_conditional hf θ₀

end DQMDensityModel

/-! ## Product-experiment comparison

The second half of `lem:frozen-product-transfer`.  `sqrtDensity_diff_eventually_le`
is the manuscript's "subtracting the two expansions" step on a common reference;
`iid_probabilityTV_eventually_le_of_windowRadius` implements
`H(P^{⊗n}, Q^{⊗n}) ≤ √n H(P,Q)` together with `d_TV ≤ H` and the scale identity
`n σ_n² = (1 + λ_n)/λ_n`; and `frozenProduct_tv_limsup_le` is
`eq:frozen-product-tv-bound`. -/

namespace DQMDensityModel

variable {μ : Measure X} [SigmaFinite μ] {U : Set (E p)}

/-- **Second-order square-root comparison on a common reference.**  For two DQM
models with the same central square root, subtracting the two DQM expansions
bounds the square-root difference by the difference of the derivatives plus a
remainder of order `o(‖t‖)`.  This is the analytic step "Subtracting the two
expansions" in `lem:frozen-product-transfer`; the frozen model is the instance
`N`, and the operator norm below is `½‖s₀ − s_𝒫‖_{L²(P₀)}` for the frozen
tangent `½ tᵀ(s₀ − s_𝒫)√p₀`. -/
theorem sqrtDensity_diff_eventually_le (M N : DQMDensityModel μ U) (θ₀ : U)
    (hroot : M.sqrtDensityMap θ₀.val = N.sqrtDensityMap θ₀.val)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ t in 𝓝 (0 : E p),
      ‖M.sqrtDensityMap (θ₀.val + t) - N.sqrtDensityMap (θ₀.val + t)‖ ≤
        (‖M.derivative θ₀ - N.derivative θ₀‖ + η) * ‖t‖ := by
  have hb := (M.difference_remainder_isLittleO N θ₀ hroot).bound (half_pos hη)
  filter_upwards [hb] with t ht
  have hD := (M.derivative θ₀ - N.derivative θ₀).le_opNorm t
  calc
    ‖M.sqrtDensityMap (θ₀.val + t) - N.sqrtDensityMap (θ₀.val + t)‖
        ≤ ‖M.sqrtDensityMap (θ₀.val + t) - N.sqrtDensityMap (θ₀.val + t) -
            (M.derivative θ₀ - N.derivative θ₀) t‖ +
            ‖(M.derivative θ₀ - N.derivative θ₀) t‖ := norm_le_norm_sub_add _ _
    _ ≤ η / 2 * ‖t‖ + ‖M.derivative θ₀ - N.derivative θ₀‖ * ‖t‖ := add_le_add ht hD
    _ = (‖M.derivative θ₀ - N.derivative θ₀‖ + η / 2) * ‖t‖ := by ring
    _ ≤ (‖M.derivative θ₀ - N.derivative θ₀‖ + η) * ‖t‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg t)

/-- The same bound is uniform in the direction: this is the manuscript's "DQM
remainders are uniform when the direction `h` ranges over the fixed compact set
`R K₀`".  The bound is radial, so no compactness of the direction set is needed
beyond boundedness. -/
theorem sqrtDensity_diff_uniform_directions (M N : DQMDensityModel μ U) (θ₀ : U)
    (hroot : M.sqrtDensityMap θ₀.val = N.sqrtDensityMap θ₀.val)
    (K : Set (E p)) (hK : ∀ h ∈ K, ‖h‖ ≤ 1) {η : ℝ} (hη : 0 < η) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ r : ℝ, 0 < r → r < ρ → ∀ h ∈ K,
      ‖M.sqrtDensityMap (θ₀.val + r • h) - N.sqrtDensityMap (θ₀.val + r • h)‖ ≤
        (‖M.derivative θ₀ - N.derivative θ₀‖ + η) * r := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp
    (M.sqrtDensity_diff_eventually_le N θ₀ hroot hη)
  refine ⟨ρ, hρ, fun r hr hrρ h hh => ?_⟩
  have hr' : (0 : ℝ) ≤ r := hr.le
  have hnorm : ‖r • h‖ = r * ‖h‖ := by rw [norm_smul, Real.norm_of_nonneg hr']
  have hmem : r • h ∈ Metric.ball (0 : E p) ρ := by
    rw [Metric.mem_ball, dist_zero_right, hnorm]
    calc r * ‖h‖ ≤ r * 1 := mul_le_mul_of_nonneg_left (hK h hh) hr'
      _ = r := mul_one r
      _ < ρ := hrρ
  have hb := hball hmem
  rw [hnorm] at hb
  calc
    ‖M.sqrtDensityMap (θ₀.val + r • h) - N.sqrtDensityMap (θ₀.val + r • h)‖
        ≤ (‖M.derivative θ₀ - N.derivative θ₀‖ + η) * (r * ‖h‖) := hb
    _ ≤ (‖M.derivative θ₀ - N.derivative θ₀‖ + η) * r :=
      mul_le_mul_of_nonneg_left (by nlinarith [hK h hh, hr'])
        (add_nonneg (norm_nonneg _) hη.le)

/-- **Window form of the product-experiment comparison.**  If the effective
radius `√n r_n` converges to `A`, then on the `r_n`-window the two `n`-fold
product experiments are eventually closer than `‖D‖ A + η`.  The proof is the
manuscript's chain `H(P^{⊗n}, Q^{⊗n}) ≤ √n H(P,Q)` together with
`d_TV ≤ H`, which in this library is the square-root iid TV bound
`iid_probabilityTV_eventually_le_of_commonCenter`. -/
theorem iid_probabilityTV_eventually_le_of_windowRadius (M N : DQMDensityModel μ U) (θ₀ : U)
    (hroot : M.sqrtDensityMap θ₀.val = N.sqrtDensityMap θ₀.val)
    (r : ℕ → ℝ) {A : ℝ} (hA : 0 ≤ A)
    (hr : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * r n) atTop (𝓝 A))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ θ : U, ‖θ.val - θ₀.val‖ ≤ r n →
      probabilityTV (iidLaw (μ.withDensity (fun x => (M.density θ.val x : ENNReal))) n)
        (iidLaw (μ.withDensity (fun x => (N.density θ.val x : ENNReal))) n) ≤
      ENNReal.ofReal (‖M.derivative θ₀ - N.derivative θ₀‖ * A + η) := by
  let D := ‖M.derivative θ₀ - N.derivative θ₀‖
  have hD : 0 ≤ D := norm_nonneg _
  have hD1 : 0 < D + 1 := by linarith
  set R' : ℝ := A + η / (2 * (D + 1)) with hR'_def
  have hR' : 0 ≤ R' := by
    rw [hR'_def]; positivity
  have hR'lt : A < R' := by
    rw [hR'_def]; have : 0 < η / (2 * (D + 1)) := by positivity
    linarith
  have hbase := M.iid_probabilityTV_eventually_le_of_commonCenter N θ₀ hroot R' hR'
    (η / 2) (half_pos hη)
  have hwin : ∀ᶠ n : ℕ in atTop, Real.sqrt (n : ℝ) * r n < R' :=
    hr.eventually (eventually_lt_nhds hR'lt)
  filter_upwards [hbase, hwin, Filter.eventually_ge_atTop 1] with n hn hwn hn1
  intro θ hθ
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn1)
  refine (hn θ ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · rw [le_div_iff₀ hs]
    have h1 : ‖θ.val - θ₀.val‖ * Real.sqrt (n : ℝ) ≤ r n * Real.sqrt (n : ℝ) :=
      mul_le_mul_of_nonneg_right hθ hs.le
    have h2 : r n * Real.sqrt (n : ℝ) < R' := by rw [mul_comm]; exact hwn
    linarith
  · have hkey : D * (η / (2 * (D + 1))) ≤ η / 2 := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (D + 1))]
      nlinarith [hη.le, hD]
    have hfin : D * R' + η / 2 ≤ D * A + η := by
      rw [hR'_def, mul_add]
      linarith
    exact hfin

/-- `eq:frozen-product-tv-bound`: the frozen product experiment is asymptotically
close to the true product experiment on every transition window.  The constant
`C * R * √((1+λ)/λ)` depends only on `λ`, `R` and the score gap `C`
(which is `½‖s₀ − s_𝒫‖_{L²(P₀)}` for the frozen tangent), and not on the
partition. -/
theorem frozenProduct_tv_limsup_le (M N : DQMDensityModel μ U) (θ₀ : U)
    (hroot : M.sqrtDensityMap θ₀.val = N.sqrtDensityMap θ₀.val)
    {C : ℝ} (hC : 0 ≤ C) (hgap : ‖M.derivative θ₀ - N.derivative θ₀‖ ≤ C)
    (e δ : ℕ → ℝ) {lam : ℝ} (hlam_pos : 0 < lam)
    (hlam : Tendsto (fun n : ℕ => dpLambda n (e n) (δ n)) atTop (𝓝 lam))
    (R : ℝ) (hR : 0 ≤ R) :
    limsup (fun n : ℕ => ⨆ (θ : U)
        (_ : ‖θ.val - θ₀.val‖ ≤ R * Real.sqrt (dpSigmaSq n (e n) (δ n))),
      probabilityTV (iidLaw (μ.withDensity (fun x => (M.density θ.val x : ENNReal))) n)
        (iidLaw (μ.withDensity (fun x => (N.density θ.val x : ENNReal))) n)) atTop ≤
      ENNReal.ofReal (C * (R * Real.sqrt ((1 + lam) / lam))) := by
  set A : ℝ := R * Real.sqrt ((1 + lam) / lam) with hA_def
  have hA : 0 ≤ A := mul_nonneg hR (Real.sqrt_nonneg _)
  -- the local scale limit `√n σ_n → √((1+λ)/λ)`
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
  · have hlt : C * A < y.toReal := by
      have h := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hy_top).mpr hy
      rwa [ENNReal.toReal_ofReal (mul_nonneg hC hA)] at h
    set η : ℝ := (y.toReal - C * A) / 2 with hη_def
    have hη : 0 < η := by rw [hη_def]; linarith
    have hypos : 0 < y.toReal := by rw [hη_def] at hη; nlinarith
    have hb := M.iid_probabilityTV_eventually_le_of_windowRadius N θ₀ hroot
      (fun n : ℕ => R * Real.sqrt (dpSigmaSq n (e n) (δ n))) hA hscale hη
    filter_upwards [hb] with n hn
    have hbnd : ‖M.derivative θ₀ - N.derivative θ₀‖ * A + η < y.toReal := by
      have hDA : ‖M.derivative θ₀ - N.derivative θ₀‖ * A ≤ C * A :=
        mul_le_mul_of_nonneg_right hgap hA
      rw [hη_def] at hη ⊢
      linarith
    calc (⨆ (θ : U) (_ : ‖θ.val - θ₀.val‖ ≤ R * Real.sqrt (dpSigmaSq n (e n) (δ n))),
          probabilityTV (iidLaw (μ.withDensity (fun x => (M.density θ.val x : ENNReal))) n)
            (iidLaw (μ.withDensity (fun x => (N.density θ.val x : ENNReal))) n))
        ≤ ENNReal.ofReal (‖M.derivative θ₀ - N.derivative θ₀‖ * A + η) :=
          iSup_le fun θ => iSup_le fun hθ => hn θ hθ
      _ < ENNReal.ofReal y.toReal := (ENNReal.ofReal_lt_ofReal_iff hypos).mpr hbnd
      _ = y := ENNReal.ofReal_toReal hy_top

end DQMDensityModel

end FormalDP
