import FormalDP.Statistics.Decision.Minimax
import FormalDP.Probability.BoundedStatistics
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Reduction to estimation without data

Suppose each target can be held fixed along a sequence of experiments
whose observations eventually coincide with the same random input.
Then any decision rule has worst-case squared risk at least the best
constant rule's risk. A Fatou argument permits infinite risks.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
namespace FormalDP
variable {Ω X Z Θ T Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Z]

/-- Comparison with the same decision rule under a reference input.
The loss need not be bounded, integrable or continuous. -/
theorem coupled_limit_loss (Q : Measure Ω) {f : Ω → X} {g : ℕ → Ω → X}
    (hf : Measurable f) (hg : ∀ m, Measurable (g m))
    (he : ∀ᵐ ω ∂Q, ∀ᶠ m in atTop, g m ω = f ω)
    (K : Kernel X Z) {L : Z → ℝ≥0∞} (hL : Measurable L) :
    (∫⁻ z, L z ∂(Q.map f).bind K) ≤ ⨆ m, ∫⁻ z, L z ∂(Q.map (g m)).bind K := by
  let ℓ (x : X) := ∫⁻ z, L z ∂K x
  have hm : Measurable ℓ := hL.lintegral_kernel
  have h (u : Ω → X) (hu : Measurable u) :
      (∫⁻ z, L z ∂(Q.map u).bind K) = ∫⁻ w, ℓ (u w) ∂Q := by
    rw [Measure.lintegral_bind K.aemeasurable hL.aemeasurable,lintegral_map hm hu]
  rw [h _ hf]
  have hlim : (∫⁻ w, ℓ (f w) ∂Q) = ∫⁻ w, liminf (fun m => ℓ (g m w)) atTop ∂Q := by
    apply lintegral_congr_ae
    filter_upwards [he] with w hw
    exact ((liminf_congr (hw.mono fun _ he' => congrArg ℓ he')).trans (liminf_const _)).symm
  rw [hlim]
  refine (lintegral_liminf_le (fun m => hm.comp (hg m))).trans ?_
  refine liminf_le_of_le (h := fun a ha => ?_)
  obtain ⟨m,hm'⟩ := ha.exists
  refine le_iSup_of_le m ?_
  rw [h _ (hg m)]
  exact hm'

variable [NormedAddCommGroup Y]

/-- Squared radius of the target set, expressed without an existence
assumption on minimizers or a finiteness assumption on the set. -/
def noDataRisk (S : Set T) (ψ : T → Y) : ℝ≥0∞ :=
  Minimax.valueOn (fun y : Y => fun t => ENNReal.ofReal (‖y - ψ t‖^2)) S

theorem noDataRisk_const (S : Set T) (ψ : T → Y) (y : Y) :
    noDataRisk S ψ ≤ ⨆ t ∈ S, ENNReal.ofReal (‖y - ψ t‖^2) := iInf_le _ y

theorem noDataRisk_symmetric [NormedSpace ℝ Y] {S : Set T} {ψ : T → Y}
    (hS : ∀ t ∈ S, ∃ u ∈ S, ψ u = -ψ t) :
    noDataRisk S ψ = ⨆ t ∈ S, ENNReal.ofReal (‖ψ t‖^2) := by
  refine le_antisymm (by simpa using noDataRisk_const S ψ 0) ?_
  refine iSup₂_le fun t ht => le_iInf fun y => ?_
  obtain ⟨u,hu,he⟩ := hS t ht
  have ha : 2 * ‖ψ t‖ ≤ ‖y - ψ t‖ + ‖y - ψ u‖ := by
    calc
      2 * ‖ψ t‖ = ‖(2 : ℝ) • ψ t‖ := by rw [norm_smul]; norm_num
      _ = ‖ψ t - ψ u‖ := by rw [he,two_smul,sub_neg_eq_add]
      _ ≤ _ := by simpa [dist_eq_norm,norm_sub_rev (ψ t) y] using dist_triangle (ψ t) y (ψ u)
  have hc : ‖ψ t‖ ≤ ‖y - ψ t‖ ∨ ‖ψ t‖ ≤ ‖y - ψ u‖ := by
    by_cases h : ‖ψ t‖ ≤ ‖y - ψ t‖
    · exact Or.inl h
    · exact Or.inr (by linarith)
  rcases hc with h|h
  · exact le_iSup₂_of_le t ht (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) h _))
  · exact le_iSup₂_of_le u hu (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) h _))

variable [NormedSpace ℝ Y] [CompleteSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y]
    [BorelSpace Y]

theorem constant_mean_le_loss (P : Measure Z) [IsProbabilityMeasure P] {δ : Z → Y}
    (hδ : Measurable δ) (y : Y) :
    ENNReal.ofReal (‖(∫ z, δ z ∂P) - y‖^2) ≤ ∫⁻ z, ENNReal.ofReal (‖δ z - y‖^2) ∂P := by
  by_cases he : (∫⁻ z, ENNReal.ofReal (‖δ z - y‖^2) ∂P) = ∞
  · rw [he]; exact le_top
  have h : Measurable (fun z => δ z - y) := hδ.sub_const _
  have hn : 0 ≤ᵐ[P] fun z => ‖δ z - y‖^2 := Eventually.of_forall fun _ => sq_nonneg _
  have hi : Integrable (fun z => ‖δ z - y‖^2) P :=
    ⟨(h.norm.pow_const _).aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hn).mpr (lt_top_iff_ne_top.mpr he)⟩
  have hh := (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mpr hi
  have hd : Integrable δ P := by
    have hu : Integrable (fun z => δ z - y + y) P :=
      (hh.integrable (by norm_num)).add (integrable_const y)
    simpa only [sub_add_cancel] using hu
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans ?_ (sq_integral_le_integral_sq hh.norm)
  have he' : (∫ z, δ z - y ∂P) = (∫ z, δ z ∂P) - y := by
    simp [integral_sub hd (integrable_const y)]
  rw [← he']
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) _

theorem noDataRisk_le_of_coupling (P : Θ → Measure X) (U : Set Θ) (φ : Θ → Y)
    (S : Set T) (ψ : T → Y) (Q : Measure Ω) [IsProbabilityMeasure Q]
    {f : Ω → X} (hf : Measurable f)
    (h : ∀ t ∈ S, ∃ (θ : ℕ → Θ) (g : ℕ → Ω → X),
      (∀ m, θ m ∈ U ∧ φ (θ m) = ψ t ∧ Measurable (g m) ∧ Q.map (g m) = P (θ m)) ∧
        ∀ᵐ ω ∂Q, ∀ᶠ m in atTop, g m ω = f ω)
    (K : Kernel X Z) [IsMarkovKernel K] {δ : Z → Y} (hδ : Measurable δ) :
    noDataRisk S ψ ≤ ⨆ θ ∈ U, ∫⁻ z, ENNReal.ofReal (‖δ z - φ θ‖^2) ∂(P θ).bind K := by
  have : IsProbabilityMeasure (Q.map f) := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  refine (noDataRisk_const S ψ (∫ z, δ z ∂(Q.map f).bind K)).trans (iSup₂_le fun t ht => ?_)
  obtain ⟨θ,g,hθ,he⟩ := h t ht
  refine (constant_mean_le_loss _ hδ _).trans ((coupled_limit_loss Q hf
    (fun m => (hθ m).2.2.1) he K (((hδ.sub_const (ψ t)).norm.pow_const 2).ennreal_ofReal)).trans
      (iSup_le fun m => ?_))
  obtain ⟨hu,hy,_,hp⟩ := hθ m
  rw [hp,← hy]
  exact le_iSup₂_of_le _ hu le_rfl

/-- Any common input submeasure contributes its mass times the risk
of the best constant decision. The statistic may be randomized and the
loss may be infinite. -/
theorem noDataRisk_le_of_overlap (P : Θ → Measure X) (U : Set Θ) (φ : Θ → Y)
    (Q : Measure X) [IsFiniteMeasure Q] (hQ : ∀ t ∈ U, Q ≤ P t)
    (K : Kernel X Z) [IsMarkovKernel K] {δ : Z → Y} (hδ : Measurable δ) :
    Q Set.univ * noDataRisk U φ ≤
      ⨆ θ ∈ U, ∫⁻ z, ENNReal.ofReal (‖δ z - φ θ‖^2) ∂(P θ).bind K := by
  let a := Q Set.univ
  by_cases ha : a = 0
  · rw [show Q Set.univ = 0 from ha,zero_mul]; exact zero_le
  have ht : a ≠ ∞ := measure_ne_top _ _
  let ν := a⁻¹ • Q.bind K
  have : IsProbabilityMeasure ν := by
    constructor
    rw [show ν = a⁻¹ • Q.bind K from rfl, smul_apply,smul_eq_mul,
      Measure.bind_apply MeasurableSet.univ K.aemeasurable]
    simp only [measure_univ,lintegral_const,one_mul]
    exact ENNReal.inv_mul_cancel ha ht
  have hm : a • ν = Q.bind K := by
    rw [show ν = a⁻¹ • Q.bind K from rfl, smul_smul, ENNReal.mul_inv_cancel ha ht,one_smul]
  refine le_trans (mul_le_mul_right (noDataRisk_const U φ (∫ z, δ z ∂ν)) _) ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun t => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun h => le_iSup₂_of_le t h ?_
  have hl := ((hδ.sub_const (φ t)).norm.pow_const 2).ennreal_ofReal
  refine le_trans (mul_le_mul_right (constant_mean_le_loss ν hδ (φ t)) a) ?_
  rw [← smul_eq_mul,← lintegral_smul_measure,hm]
  rw [Measure.lintegral_bind K.aemeasurable hl.aemeasurable,
    Measure.lintegral_bind K.aemeasurable hl.aemeasurable]
  exact lintegral_mono' (hQ t h) le_rfl

end FormalDP
end
