import FormalDP.PrivateStatistics.Risk.Minimax
import FormalDP.Analysis.Asymptotics

/-! # Uniform target perturbations of private quadratic risk
The comparison holds for every estimator, including infinite risks. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace Topology
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {n m : ℕ}

/-- Young's inequality compares errors around two nearby targets. -/
theorem quadraticLoss_target_perturbation {W : E m →L[ℝ] E m} (hW : PositiveSemidefinite W)
    {s t : E m} {δ ε : ℝ} (_hδ : 0 ≤ δ) (hε : 0 < ε) (hst : weightedNorm W (s-t) ≤ δ) (z : E m) :
    quadraticLoss W t z ≤ ENNReal.ofReal (1+ε)*quadraticLoss W s z + ENNReal.ofReal ((1+ε⁻¹)*δ^2) := by
  obtain ⟨A, hA⟩ := positiveSemidefinite_exists_gram hW
  rw [← hA, weightedNorm_gram] at hst
  have hn : ‖A (z-t)‖ ≤ ‖A (z-s)‖+δ := by
    have he : z-t = (z-s)+(s-t) := by abel
    rw [he, map_add]
    exact (norm_add_le _ _).trans (add_le_add le_rfl hst)
  have hy : (‖A (z-s)‖+δ)^2 ≤ (1+ε)*‖A (z-s)‖^2+(1+ε⁻¹)*δ^2 := by
    apply (mul_le_mul_iff_right₀ hε).mp
    field_simp
    nlinarith [sq_nonneg (ε*‖A (z-s)‖-δ)]
  have hh : ‖A (z-t)‖^2 ≤ (1+ε)*‖A (z-s)‖^2+(1+ε⁻¹)*δ^2 :=
    (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans hy
  unfold quadraticLoss
  rw [← hA, gram_inner, gram_inner, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 1+ε),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal hh

/-- The same comparison survives integration under any probability experiment. -/
theorem quadraticRisk_target_perturbation (K : EstimatorKernel X n m)
    (P : Measure (Dataset X n)) [IsProbabilityMeasure P]
    {W : E m →L[ℝ] E m} (hW : PositiveSemidefinite W) {s t : E m}
    {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 < ε) (hst : weightedNorm W (s-t) ≤ δ) :
    quadraticRisk K P W t ≤ ENNReal.ofReal (1+ε)*quadraticRisk K P W s + ENNReal.ofReal ((1+ε⁻¹)*δ^2) := by
  have hm : Measurable (fun z => ENNReal.ofReal (1+ε)*quadraticLoss W s z) :=
    measurable_const.mul (measurable_quadraticLoss W s)
  unfold quadraticRisk mechanismRisk
  calc
    _ ≤ ∫⁻ S, ∫⁻ z, ENNReal.ofReal (1+ε)*quadraticLoss W s z +
        ENNReal.ofReal ((1+ε⁻¹)*δ^2) ∂K.kernel S ∂P := by
      apply lintegral_mono
      intro S
      exact lintegral_mono (quadraticLoss_target_perturbation hW hδ hε hst)
    _ = _ := by
      simp_rw [lintegral_add_left hm, lintegral_const_mul _ (measurable_quadraticLoss W s)]
      simp only [lintegral_const, measure_univ, mul_one]
      rw [lintegral_add_left (measurable_const.fun_mul (measurable_conditionalRisk K _ (measurable_quadraticLoss W s))),
        lintegral_const_mul _ (measurable_conditionalRisk K _ (measurable_quadraticLoss W s))]
      simp

/-- Uniform target perturbations compare the full private minimax problems.
The probability assumption is needed only on the risk set. -/
theorem privateMinimaxRisk_target_perturbation {Θ : Type*} (P : Θ → Measure X)
    (s t : Θ → E m) (n : ℕ) (ρ : ℝ) (T : Set Θ)
    (hP : ∀ θ ∈ T, IsProbabilityMeasure (P θ))
    {W : E m →L[ℝ] E m} (hW : PositiveSemidefinite W) {δ ε : ℝ}
    (hδ : 0 ≤ δ) (hε : 0 < ε) (hst : ∀ θ ∈ T, weightedNorm W (s θ-t θ) ≤ δ) :
    privateMinimaxRisk P t n ρ W T ≤ ENNReal.ofReal (1+ε)*privateMinimaxRisk P s n ρ W T +
      ENNReal.ofReal ((1+ε⁻¹)*δ^2) := by
  have ha : ENNReal.ofReal (1+ε) ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (by linarith))
  conv_rhs => rw [privateMinimaxRisk, ENNReal.mul_iInf_of_ne ha ENNReal.ofReal_ne_top, ENNReal.iInf_add]
  apply le_iInf
  intro K
  apply (privateMinimaxRisk_le P t K.val K.property W T).trans
  apply iSup_le
  intro θ
  haveI := hP θ.val θ.property
  exact (quadraticRisk_target_perturbation K.val (iidLaw (P θ.val) n) hW hδ hε (hst θ.val θ.property)).trans
    (add_le_add (mul_le_mul_right (le_worstCaseQuadraticRisk P s K.val W T θ.val θ.property) _) le_rfl)

/-- The target comparison on the natural squared-error scale. -/
theorem privateMinimaxRisk_target_perturbation_scaled {Θ : Type*} (P : Θ → Measure X)
    (s t : Θ → E m) (n : ℕ) (ρ : ℝ) (T : Set Θ)
    (hP : ∀ θ ∈ T, IsProbabilityMeasure (P θ))
    {W : E m →L[ℝ] E m} (hW : PositiveSemidefinite W) {σ ε : ℝ}
    (hσ : 0 < σ) (hε : 0 < ε)
    (hst : ∀ θ ∈ T, weightedNorm W (s θ-t θ) ≤ ε*σ) :
    ENNReal.ofReal ((σ^2)⁻¹)*privateMinimaxRisk P t n ρ W T ≤
      ENNReal.ofReal (1+ε)*(ENNReal.ofReal ((σ^2)⁻¹)*privateMinimaxRisk P s n ρ W T)+
      ENNReal.ofReal (ε^2+ε) := by
  have hh := mul_le_mul_right
    (privateMinimaxRisk_target_perturbation P s t n ρ T hP hW (mul_pos hε hσ).le hε hst)
    (ENNReal.ofReal ((σ^2)⁻¹))
  rw [mul_add, ← mul_assoc, mul_comm (ENNReal.ofReal ((σ^2)⁻¹)) (ENNReal.ofReal (1+ε)),
    mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ (σ^2)⁻¹)] at hh
  have he : (σ^2)⁻¹*((1+ε⁻¹)*(ε*σ)^2) = ε^2+ε := by
    field_simp
  simpa only [he] using hh

/-- Uniformly negligible changes of target preserve the full normalized private
minimax limit. The targets and risk sets may vary with the sample size. -/
theorem privateMinimaxRisk_target_perturbation_tendsto {Θ : Type*} (P : Θ → Measure X)
    (s t : ℕ → Θ → E m) (ρ σ : ℕ → ℝ) (T : ℕ → Set Θ)
    (hP : ∀ᶠ n in atTop, ∀ θ ∈ T n, IsProbabilityMeasure (P θ))
    {W : E m →L[ℝ] E m} (hW : PositiveSemidefinite W)
    (hσ : ∀ᶠ n in atTop, 0 < σ n)
    (hst : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∀ θ ∈ T n, weightedNorm W (s n θ-t n θ) ≤ ε*σ n)
    {C : ℝ≥0∞}
    (hs : Tendsto (fun n => ENNReal.ofReal (((σ n)^2)⁻¹)*
      privateMinimaxRisk P (s n) n (ρ n) W (T n)) atTop (𝓝 C)) :
    Tendsto (fun n => ENNReal.ofReal (((σ n)^2)⁻¹)*
      privateMinimaxRisk P (t n) n (ρ n) W (T n)) atTop (𝓝 C) := by
  apply tendsto_of_mutual_ennreal_approx hs
  intro ε hε
  filter_upwards [hP, hσ, hst ε hε] with n hn hp he
  refine ⟨privateMinimaxRisk_target_perturbation_scaled P (s n) (t n) n (ρ n) (T n)
    hn hW hp hε he, ?_⟩
  apply privateMinimaxRisk_target_perturbation_scaled P (t n) (s n) n (ρ n) (T n) hn hW hp hε
  intro θ hθ
  have hn : weightedNorm W (t n θ-s n θ) = weightedNorm W (s n θ-t n θ) := by
    have heq : t n θ-s n θ = -(s n θ-t n θ) := by abel
    simp only [heq, weightedNorm, map_neg, inner_neg_neg]
  rw [hn]
  exact he θ hθ

end FormalDP
end
