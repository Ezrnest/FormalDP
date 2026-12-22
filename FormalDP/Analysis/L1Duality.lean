import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.Holder

/-! Real L¹ duality on a probability space with a globally bounded measurable
representative. The proof uses the contractive L² inclusion, Hilbert-space
Riesz representation, indicator tests for the essential bound, and density of
simple functions. This supplies the L∞ representation step in the DP
minimum-sensitivity construction without strengthening L¹ scores to L². -/

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

private def l2ToL1Linear : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 1 μ where
  toFun f := ⟨f.val, (Lp.antitone (μ := μ) (by norm_num : (1 : ℝ≥0∞) ≤ 2)) f.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem l2ToL1Linear_norm_le (f : Lp ℝ 2 μ) : ‖l2ToL1Linear μ f‖ ≤ ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) (Lp.aestronglyMeasurable f))

private def l2ToL1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 1 μ :=
  (l2ToL1Linear μ).mkContinuous 1 (fun f => by simpa using l2ToL1Linear_norm_le μ f)

private theorem l1Functional_l2_representation (L : Lp ℝ 1 μ →L[ℝ] ℝ) :
    ∃ b : Lp ℝ 2 μ, ∀ f : Lp ℝ 2 μ,
      L (l2ToL1 μ f) = ∫ x, b x * f x ∂μ := by
  let b := (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)).symm (L.comp (l2ToL1 μ))
  refine ⟨b, fun f => ?_⟩
  have h := InnerProductSpace.toDual_symm_apply (x := f) (y := L.comp (l2ToL1 μ))
  calc
    L (l2ToL1 μ f) = ⟪b, f⟫ := h.symm
    _ = _ := by simp only [L2.inner_def, RCLike.inner_apply, conj_trivial, mul_comm]

private theorem l1Functional_representer_bound (L : Lp ℝ 1 μ →L[ℝ] ℝ)
    (b : Lp ℝ 2 μ) (hb : ∀ f : Lp ℝ 2 μ,
      L (l2ToL1 μ f) = ∫ x, b x * f x ∂μ) :
    ∀ᵐ x ∂μ, |b x| ≤ ‖L‖ := by
  have hbi : Integrable b μ := (Lp.memLp b).integrable (by norm_num)
  have hset (s : Set X) (hs : MeasurableSet s) :
      |∫ x in s, b x ∂μ| ≤ ‖L‖ * μ.real s := by
    let f : X → ℝ := s.indicator (fun _ => 1)
    have hf : MemLp f 2 μ := (memLp_const (1 : ℝ)).indicator hs
    let g : Lp ℝ 2 μ := hf.toLp f
    have hg : ⇑g =ᵐ[μ] f := MemLp.coeFn_toLp hf
    have hg1 : ⇑(l2ToL1 μ g) =ᵐ[μ] f := hg
    have hpair : (∫ x, b x * g x ∂μ) = ∫ x in s, b x ∂μ := by
      calc
        _ = ∫ x, s.indicator (fun x => b x) x ∂μ := by
          apply integral_congr_ae
          filter_upwards [hg] with x hx
          rw [hx]
          by_cases hxs : x ∈ s <;> simp [f, hxs]
        _ = _ := integral_indicator hs
    have hn : ‖l2ToL1 μ g‖ = μ.real s := by
      rw [L1.norm_eq_integral_norm]
      calc
        _ = ∫ x, f x ∂μ := by
          apply integral_congr_ae
          filter_upwards [hg1] with x hx
          rw [hx]
          by_cases hxs : x ∈ s <;> simp [f, hxs]
        _ = _ := by simp [f, integral_indicator hs]
    calc
      _ = ‖L (l2ToL1 μ g)‖ := by rw [hb g, hpair, Real.norm_eq_abs]
      _ ≤ ‖L‖ * ‖l2ToL1 μ g‖ := L.le_opNorm _
      _ = _ := by rw [hn]
  have hu : ⇑b ≤ᵐ[μ] (fun _ => ‖L‖) :=
    ae_le_of_forall_setIntegral_le hbi (integrable_const _) (by
      intro s hs _
      calc
        _ ≤ |∫ x in s, b x ∂μ| := le_abs_self _
        _ ≤ ‖L‖ * μ.real s := hset s hs
        _ = _ := by simp [mul_comm])
  have hl : (fun _ => -‖L‖) ≤ᵐ[μ] ⇑b :=
    ae_le_of_forall_setIntegral_le (integrable_const _) hbi (by
      intro s hs _
      have h := (abs_le.mp (hset s hs)).1
      simpa [mul_comm] using h)
  filter_upwards [hu, hl] with x hxu hxl
  exact abs_le.mpr ⟨hxl, hxu⟩

/-- Every real continuous functional on L¹ of a probability space is integration
against a measurable representative bounded on the entire sample space by
its operator norm. No topological or separability assumption on the sample
space is needed. -/
theorem exists_bounded_l1Functional_representation (L : Lp ℝ 1 μ →L[ℝ] ℝ) :
    ∃ c : X → ℝ, Measurable c ∧ (∀ x, |c x| ≤ ‖L‖) ∧
      ∀ f : Lp ℝ 1 μ, L f = ∫ x, c x * f x ∂μ := by
  classical
  obtain ⟨b, hb⟩ := l1Functional_l2_representation μ L
  have hbnd := l1Functional_representer_bound μ L b hb
  let c : X → ℝ := fun x => if |b x| ≤ ‖L‖ then b x else 0
  have hcm : Measurable c := by
    exact Measurable.ite
      (measurableSet_le (continuous_abs.measurable.comp (Lp.stronglyMeasurable b).measurable) measurable_const)
      (Lp.stronglyMeasurable b).measurable measurable_const
  have hcb (x : X) : |c x| ≤ ‖L‖ := by
    dsimp [c]
    split_ifs with hx
    · exact hx
    · simpa only [abs_zero] using norm_nonneg L
  have hceq : c =ᵐ[μ] ⇑b := by
    filter_upwards [hbnd] with x hx
    simp [c, hx]
  have hcLp : MemLp c ∞ μ := memLp_top_of_bound hcm.aestronglyMeasurable ‖L‖
    (ae_of_all _ (by simpa only [Real.norm_eq_abs] using hcb))
  let G : Lp ℝ 1 μ →L[ℝ] ℝ :=
    (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ ∞ 1 (hcLp.toLp c)
  have hG (f : Lp ℝ 1 μ) : G f = ∫ x, c x * f x ∂μ := by
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [hcLp.coeFn_toLp] with x hx
    simp only [ContinuousLinearMap.mul_apply', hx]
  have hGL2 (f : Lp ℝ 2 μ) : L (l2ToL1 μ f) = G (l2ToL1 μ f) := by
    rw [hb f, hG]
    apply integral_congr_ae
    filter_upwards [hceq] with x hx
    change b x * f x = c x * f x
    rw [hx]
  have hLG : ∀ f : Lp ℝ 1 μ, L f = G f := by
    refine Lp.induction (by norm_num : (1 : ℝ≥0∞) ≠ ∞)
      (fun f : Lp ℝ 1 μ => L f = G f) ?_ ?_ ?_
    · intro k s hs hμs
      let f : Lp ℝ 2 μ := indicatorConstLp 2 hs hμs.ne k
      have he : l2ToL1 μ f =
          (Lp.simpleFunc.indicatorConst 1 hs hμs.ne k : Lp ℝ 1 μ) := by
        apply Lp.ext
        exact (indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμs.ne) (c := k)).trans
          (indicatorConstLp_coeFn (p := 1) (hs := hs) (hμs := hμs.ne) (c := k)).symm
      rw [← he]
      exact hGL2 f
    · intro f g hf hg _ hLf hLg
      rw [map_add, map_add, hLf, hLg]
    · exact isClosed_eq L.continuous G.continuous
  exact ⟨c, hcm, hcb, fun f => (hLG f).trans (hG f)⟩

/-- Function-level form of the L¹ representation, suitable for actual score
functions rather than only equivalence classes. -/
theorem exists_bounded_l1Functional_representation_integrable
    (L : Lp ℝ 1 μ →L[ℝ] ℝ) :
    ∃ c : X → ℝ, Measurable c ∧ (∀ x, |c x| ≤ ‖L‖) ∧
      ∀ (f : X → ℝ) (hf : Integrable f μ),
        L (hf.toL1 f) = ∫ x, c x * f x ∂μ := by
  obtain ⟨c, hcm, hcb, hc⟩ := exists_bounded_l1Functional_representation μ L
  refine ⟨c, hcm, hcb, fun f hf => (hc (hf.toL1 f)).trans ?_⟩
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toL1] with x hx
  rw [hx]

end FormalDP
