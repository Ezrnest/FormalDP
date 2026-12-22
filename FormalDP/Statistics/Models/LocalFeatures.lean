import FormalDP.Statistics.Models.OrthonormalFeatures

/-!
# Local finite dimensional approximations

The coefficient vector is allowed to vary across cells. Normalizing
local features at scale √p keeps the lower frame constant independent
of the number of cells. No pointwise bound on a regression function
is needed for the approximation criterion.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p r : ℕ} {K C R B : ℝ}

namespace RegressionFunction

theorem norm_sq (f : RegressionFunction μ) :
    ‖f.toLp‖^2 = ∫ x, (f.eval x)^2 ∂μ := by
  rw [real_l2_norm_sq]
  exact integral_congr_ae (f.memLp.coeFn_toLp.mono fun _ h => congrArg (· ^ 2) h)

theorem sub_norm_sq (f g : RegressionFunction μ) :
    ‖f.toLp - g.toLp‖^2 = ∫ x, (f.eval x - g.eval x)^2 ∂μ := by
  rw [real_l2_norm_sq]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub f.toLp g.toLp,f.memLp.coeFn_toLp,g.memLp.coeFn_toLp] with x hs hf hg
  rw [hs,Pi.sub_apply]
  exact congrArg (· ^ 2) (congrArg₂ (· - ·) hf hg)

end RegressionFunction

structure LocalFeatures (μ : Measure X) (p r : ℕ) (K C : ℝ) where
  cell : X → Fin p
  v : X → E r
  measurable_cell : Measurable cell
  measurable : Measurable v
  K_ge : 1 ≤ K
  C_ge : 1 ≤ C
  bound : ∀ x, ‖v x‖ ≤ Real.sqrt p * K
  lower : ∀ c : Fin p → E r, ∑ j, ‖c j‖^2 ≤ C * ∫ x, ⟪v x,c (cell x)⟫^2 ∂μ

namespace LocalFeatures
variable (V : LocalFeatures μ p r K C)

include V in
theorem K_pos : 0 < K := lt_of_lt_of_le zero_lt_one V.K_ge

include V in
theorem C_pos : 0 < C := lt_of_lt_of_le zero_lt_one V.C_ge

def fit (c : Fin p → E r) (x : X) := ⟪V.v x,c (V.cell x)⟫

theorem measurable_fit (c : Fin p → E r) : Measurable (V.fit c) :=
  (continuous_fst.inner (𝕜 := ℝ) continuous_snd).measurable.comp
    (V.measurable.prodMk ((measurable_of_finite c).comp V.measurable_cell))

theorem fit_abs (c : Fin p → E r) (x : X) :
    |V.fit c x| ≤ Real.sqrt p * K * ‖c (V.cell x)‖ :=
  (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (V.bound _) (norm_nonneg _))

theorem fit_sub (c d : Fin p → E r) (x : X) :
    V.fit (c-d) x = V.fit c x - V.fit d x := by
  simp [fit,inner_sub_right]

theorem lower_sub (c d : Fin p → E r) :
    ∑ j, ‖c j - d j‖^2 ≤ C * ∫ x, (V.fit c x - V.fit d x)^2 ∂μ := by
  simpa only [fit,Pi.sub_apply,inner_sub_right] using V.lower (c-d)

variable [IsProbabilityMeasure μ]

theorem memLp_fit (c : Fin p → E r) : MemLp (V.fit c) 2 μ := by
  apply MemLp.of_bound (V.measurable_fit c).aestronglyMeasurable (Real.sqrt p*K*‖c‖)
  refine ae_of_all _ fun x => ?_
  rw [Real.norm_eq_abs]
  exact (V.fit_abs c x).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm c _)
    (mul_nonneg (Real.sqrt_nonneg _) V.K_pos.le))

def regression (c : Fin p → E r) : RegressionFunction μ :=
  ⟨V.fit c,V.measurable_fit c,V.memLp_fit c⟩

def Approximates (f : RegressionFunction μ) (B : ℝ) : Prop :=
  ∃ c : Fin p → E r, (∫ x, (f.eval x - V.fit c x)^2 ∂μ) ≤ B

theorem coefficients {f : RegressionFunction μ} (h : V.Approximates f B)
    (hf : ‖f.toLp‖^2 ≤ R^2) (hb : B ≤ R^2) :
    ∃ c : Fin p → E r, (∫ x, (f.eval x - V.fit c x)^2 ∂μ) ≤ B ∧
      ∑ j, ‖c j‖^2 ≤ 4*C*R^2 := by
  obtain ⟨c,hc⟩ := h
  refine ⟨c,hc,(V.lower c).trans ?_⟩
  let g := V.regression c
  have hh : ‖f.toLp - g.toLp‖^2 ≤ R^2 := by
    rw [RegressionFunction.sub_norm_sq]
    exact hc.trans hb
  have hg : ‖g.toLp‖^2 ≤ 4 * R^2 := by
    have hu := norm_sub_le f.toLp (f.toLp - g.toLp)
    rw [sub_sub_cancel] at hu
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hu 2,
      sq_nonneg (‖f.toLp‖ - ‖f.toLp - g.toLp‖)]
  have he := mul_le_mul_of_nonneg_left hg V.C_pos.le
  rw [RegressionFunction.norm_sq] at he
  exact he.trans_eq (by ring)


end LocalFeatures
end FormalDP
end
