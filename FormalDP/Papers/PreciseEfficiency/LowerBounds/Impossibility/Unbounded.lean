import FormalDP.PrivateStatistics.Risk.Minimax

/-!
# Infinite private minimax risk on domains of unbounded weighted diameter

Manuscript `prop:unbounded-impossibility`. No statistical regularity or
identifiability is required. The testing constant is uniform in the mechanism;
its numerical value need not match the sharper bound in the manuscript proof.
-/
noncomputable section
namespace FormalDP
open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
variable {X Θ : Type*} [MeasurableSpace X] {p n : ℕ}

theorem IsZCDP.worstCaseQuadraticRisk_eq_top_of_unbounded (K : EstimatorKernel X n p)
    {ρ : ℝ} (hK : IsZCDP K ρ) (hρ : 0 ≤ ρ)
    (P : Θ → Measure X) (target : Θ → E p) (W : E p →L[ℝ] E p)
    (hW : PositiveSemidefinite W) (T : Set Θ)
    (hP : ∀ θ ∈ T, IsProbabilityMeasure (P θ))
    (hdiam : ∀ B : ℝ, ∃ a ∈ T, ∃ b ∈ T,
      B < ⟪target a - target b, W (target a - target b)⟫) :
    worstCaseQuadraticRisk P target K W T = ⊤ := by
  by_contra hfinite
  let R := worstCaseQuadraticRisk P target K W T
  let c := groupTestingLowerBound n ρ
  have hct : c ≠ ⊤ := ne_top_of_le_ne_top (by norm_num : (1 / 2 : ℝ≥0∞) ≠ ⊤)
    (min_le_left _ _)
  have hc : 0 < c.toReal := ENNReal.toReal_pos (ne_of_gt (groupTestingLowerBound_pos n ρ)) hct
  have hRR : R + R ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hfinite, hfinite⟩
  obtain ⟨a, ha, b, hb, hd⟩ := hdiam (4 * (R + R).toReal / c.toReal)
  let _ := hP a ha
  let _ := hP b hb
  have hl := hK.iidQuadraticRisk_pair_lower K hρ P target W hW a b
  have haR : iidQuadraticRisk P target K W a ≤ R := le_iSup_of_le ⟨a, ha⟩ le_rfl
  have hbR : iidQuadraticRisk P target K W b ≤ R := le_iSup_of_le ⟨b, hb⟩ le_rfl
  have hh := ENNReal.toReal_mono hRR (hl.trans (add_le_add haR hbR))
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg (hW.2 _) (by norm_num))] at hh
  have hd' := (div_lt_iff₀ hc).mp hd
  change _ * c.toReal ≤ _ at hh
  nlinarith

theorem privateMinimaxRisk_eq_top_of_unbounded (P : Θ → Measure X) (target : Θ → E p)
    (n : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) (W : E p →L[ℝ] E p)
    (hW : PositiveSemidefinite W) (T : Set Θ)
    (hP : ∀ θ ∈ T, IsProbabilityMeasure (P θ))
    (hdiam : ∀ B : ℝ, ∃ a ∈ T, ∃ b ∈ T,
      B < ⟪target a - target b, W (target a - target b)⟫) :
    privateMinimaxRisk P target n ρ W T = ⊤ := by
  refine top_unique ((le_privateMinimaxRisk_iff P target n ρ W T ⊤).mpr fun K hK => ?_)
  exact (hK.worstCaseQuadraticRisk_eq_top_of_unbounded K hρ P target W hW T hP hdiam).ge
end FormalDP
namespace FormalDP
open MeasureTheory
open scoped ENNReal RealInnerProductSpace
variable {X Θ : Type*} [MeasurableSpace X] {p : ℕ}
/-- Original infinite-diameter formulation, including singular loss weights. -/
theorem privateMinimaxRisk_eq_top_of_iSup_quadraticLoss (P : Θ → Measure X)
    (target : Θ → E p) (n : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W) (T : Set Θ)
    (hP : ∀ θ ∈ T, IsProbabilityMeasure (P θ))
    (hdiam : (⨆ a : T, ⨆ b : T, quadraticLoss W (target a.val) (target b.val)) = ⊤) :
    privateMinimaxRisk P target n ρ W T = ⊤ := by
  apply privateMinimaxRisk_eq_top_of_unbounded P target n ρ hρ W hW T hP
  intro B
  by_contra hn
  push Not at hn
  have hh : (⨆ a : T, ⨆ b : T, quadraticLoss W (target a.val) (target b.val)) ≤
      ENNReal.ofReal B := by
    apply iSup_le
    intro a
    apply iSup_le
    intro b
    exact ENNReal.ofReal_le_ofReal (hn b.val b.property a.val a.property)
  rw [hdiam] at hh
  exact ENNReal.ofReal_ne_top (top_le_iff.mp hh)
end FormalDP
end
