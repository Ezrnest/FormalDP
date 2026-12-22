import FormalDP.Statistics.Models.CorrelatedRegression
import FormalDP.Papers.FederatedVanTrees.Regression.RegressionRank
import FormalDP.Papers.FederatedVanTrees.Regression.MeanAchievability
import FormalDP.Papers.FederatedVanTrees.Design.InformationEnvelope

/-!
# Why the conditional error model matters in IV.4 and IV.5

If only the two marginals in `eq:app-heterogeneous-linear-regression-model`
are imposed, a single private scalar mean can beat either asserted
lower bound. Even the regular examples have known, parameter-independent
design and noise, and are i.i.d. within the experiment.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
open scoped Matrix MatrixOrder Matrix.Norms.Elementwise
open CosinePrior ClippedLocation Filter
namespace CorrelatedRegression

local notation "Row" => E 1 × E 1
local notation "Mat" => Matrix (Fin 1) (Fin 1) ℝ
variable {τ δ : ℝ} {n : ℕ}

def statistic (τ : ℝ) (z : Row) : E 1 := WithLp.toLp 2 fun _ => clip 2 (ratio τ z)

@[fun_prop]
theorem measurable_statistic (τ : ℝ) : Measurable (statistic τ) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 1 => ℝ)).measurable.comp
    (measurable_pi_lambda _ fun _ => (continuous_clip _).measurable.comp (measurable_ratio _))

theorem diameter (τ : ℝ) : DiameterLE (statistic τ) 4 := by
  intro x y
  have hh (z) : ‖statistic τ z‖ ≤ 2 := by
    refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    have h := norm_sq_le 1 2 (θ := statistic τ z) (fun _ => clip_le (by norm_num) _)
    simpa using h
  exact (norm_sub_le _ _).trans (by linarith [hh x,hh y])

def samples (τ δ : ℝ) (n : ℕ) (θ : E 1) (_ : Unit) := iidLaw (law τ δ θ) n

def risk (τ δ : ℝ) (n : ℕ) := federatedMinimaxRisk (X := fun _ : Unit => Row)
  (fun _ => n) (fun _ => 1) (cube 1 1) (samples τ δ n) id

def error (v : ℝ) (n : ℕ) := (4/3)^2 * (v/n + 4^2 / (2 * (n:ℝ)^2 * 1))

theorem achieves (τ : ℝ) (hv : truncated (ratioNoise δ) 2 ≤ 1/4) (hn : 0 < n) :
    OneRound.Achieves (X := fun _ : Unit => Row) (E 1)
      (fun _ => n) (fun _ => 1) (cube 1 1) (samples τ δ n) id
      (ENNReal.ofReal (error (truncated (ratioNoise δ) 2) n)) := by
  have he : truncated (ratioNoise δ) (1+2*(1/2)) ≤ (1/2)^2 := by norm_num; exact hv
  obtain ⟨T,hT,ht⟩ := truncated_readout (by norm_num : (0:ℝ) < 1/2) he 1
  simp only [show (1:ℝ) + 2*(1/2) = 2 by norm_num] at ht
  let M := boundedGaussianMean (statistic τ) (measurable_statistic τ) 4 n 1
  have hk : IsZCDP M 1 := boundedGaussianMean_isZCDP _ _ (by norm_num) (diameter τ) n one_pos
  haveI hp (θ : E 1) (u : Unit) : IsProbabilityMeasure (samples τ δ n θ u) := by
    unfold samples
    infer_instance
  apply OneRound.achieves (fun _ => M) (fun _ => hk) (fun z => T (z ()))
    (hT.comp (measurable_pi_apply ()))
  intro θ hθ
  let Q := (iidLaw (law τ δ θ) n).bind M.kernel
  let e (z : E 1) := ENNReal.ofReal (‖T z - θ‖^2)
  have he' : Measurable e := by unfold e; fun_prop
  have hx := measurePreserving_eval (fun _ : Unit => Q) ()
  change (∫⁻ z, e (z ()) ∂Measure.pi (fun _ : Unit => Q)) ≤ _
  rw [← lintegral_map he' hx.measurable,hx.map_eq]
  let m := coords (moment (ratioNoise δ) 2) θ
  let u := truncated (ratioNoise δ) 2 / n + 4^2 / (2 * (n:ℝ)^2 * 1)
  have hm (j : Fin 1) : MeanVariance Q (fun z => z j) (m j) u := by
    apply boundedGaussianMean_moments (measurable_statistic τ) hn one_pos j
    fin_cases j
    exact clipped_ratio _ _ _ ((hθ 0).trans (by norm_num))
  have hr := MeanVariance.vector_risk (T := id) (θ := m) (e := fun _ => u) hm
  rw [Fin.sum_univ_one] at hr
  have hv' : 0 ≤ (4/3:ℝ)^2 := by norm_num
  rw [error,ENNReal.ofReal_mul hv']
  refine le_trans ?_ (mul_le_mul_right hr (ENNReal.ofReal ((4/3:ℝ)^2)))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  rw [← ENNReal.ofReal_mul hv']
  exact ENNReal.ofReal_le_ofReal (ht θ hθ z)

/-- The one-dimensional unit ball and the cube describe exactly
the same minimax problem with identity prediction. -/
theorem target_eq (τ δ : ℝ) (n : ℕ) :
    projectedMinimaxRisk (X := fun _ : Unit => Row) (fun _ => n) (fun _ => 1)
      (Metric.closedBall 0 1) (samples τ δ n) (ContinuousLinearMap.id ℝ (E 1)) = risk τ δ n := by
  have he : Metric.closedBall (0 : E 1) 1 = cube 1 1 := by
    ext x
    rw [Metric.mem_closedBall,dist_zero_right]
    have hn : ‖x‖ = |x 0| := by
      apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
      rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_one,sq_abs]
    rw [hn]
    exact ⟨fun h j => (Subsingleton.elim 0 j : (0 : Fin 1) = j) ▸ h,fun h => h 0⟩
  rw [he]
  rfl

theorem standard_marginals (h : τ^2 + δ^2 = 1) (θ : E 1) :
    (law τ δ θ).map Prod.fst = stdGaussian (E 1) ∧
    designMoment ((law τ δ θ).map Prod.fst) = 1 ∧
    (law τ δ θ).map (fun z => z.2 - linearRegressionPredictor z.1 θ) = stdGaussian (E 1) :=
  ⟨design_law _ _ _,by rw [design_law,FedGaussian.standard_moment],residual_law h θ⟩

/-- The right hand side of IV.4 with a single client and
d = ρ = σ = Σ = 1. -/
def scalarEnvelope (c : ℝ) (n : ℕ) :=
  ⨅ B : Mat, ⨅ _ : B ∈ spectralAllocations
    (informationProjection (Matrix.PosSemidef.one (n := Fin 1)))
    ((Real.exp 2 - 1) * n),
    ENNReal.ofReal (Matrix.trace ((c • (1 : Mat) + (n:ℝ) • B)⁻¹))

theorem envelope_lower {c : ℝ} (hc : 0 < c) (n : ℕ) :
    ENNReal.ofReal (1/(c+n)) ≤ scalarEnvelope c n := by
  refine le_iInf fun B => le_iInf fun hb => ENNReal.ofReal_le_ofReal ?_
  have hu := spectralAllocations_le_one (informationProjection_hermitian _)
    (informationProjection_idempotent _) hb
  have hp := (Matrix.PosDef.one.smul hc).add_posSemidef (hu.1.smul (Nat.cast_nonneg (α := ℝ) n))
  have hl : ((c+n) • (1 : Mat) - (c • (1 : Mat) + (n:ℝ) • B)).PosSemidef := by
    rw [add_smul,add_sub_add_left_eq_sub,← smul_sub]
    exact hu.2.1.smul (by positivity)
  have he := trace_inverse_lower hp Matrix.PosDef.one (by positivity : 0 < c+n) hl (1 : Mat)
  simpa using he

/-- An explicit finite sample bound shared by the regular models
and the limiting noiseless-ratio example. -/
theorem error_small {v C : ℝ} (hv : v ≤ C/4) (hC : 0 < C) (hn : 64/C < (n:ℝ)) :
    error v n < C/n := by
  have hn' : 0 < (n:ℝ) := lt_trans (by positivity) hn
  rw [div_lt_iff₀ hC] at hn
  unfold error
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hv hn'.le]

theorem regular_small {C : ℝ} (hC : 0 < C) :
    ∃ τ δ : ℝ, 0 < δ ∧ τ^2 + δ^2 = 1 ∧
      ∀ᶠ n : ℕ in atTop, risk τ δ n < ENNReal.ofReal (C/n) := by
  obtain ⟨τ,δ,hδ,he,hv⟩ := exists_regular_small
    (show (0:ℝ) < min (1/4) (C/4) by positivity)
  refine ⟨τ,δ,hδ,he,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (64/C)),
    eventually_gt_atTop (0:ℕ)] with n hn hn'
  exact lt_of_le_of_lt (achieves τ (le_min_iff.mp hv).1 hn').minimax_le
    ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      (error_small (le_min_iff.mp hv).2 hC hn))

/-- The same, fixed, regular Gaussian experiment violates IV.4 for
every positive choice of prior constant when only the marginal
noise distribution and the design second moment are specified. -/
theorem no_marginal_envelope :
    ∃ τ δ : ℝ, 0 < δ ∧ τ^2 + δ^2 = 1 ∧
      ∀ c : ℝ, 0 < c → ∀ᶠ n : ℕ in atTop, risk τ δ n < scalarEnvelope c n := by
  obtain ⟨τ,δ,hδ,he,hv⟩ := regular_small (show (0:ℝ) < 1/2 by norm_num)
  refine ⟨τ,δ,hδ,he,fun c hc => ?_⟩
  filter_upwards [hv,tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop c)]
    with n hn hn'
  have hu : c < (n:ℝ) := hn'
  have hv := hc.trans hu
  refine hn.trans_le (le_trans (ENNReal.ofReal_le_ofReal ?_) (envelope_lower hc n))
  rw [div_le_div_iff₀ hv (by positivity)]
  linarith

/-- The IV.5 rate with q = r = ρ = σ = 1. -/
theorem unit_rate (hn : 0 < n) :
    min (1:ℝ) (max (1/n) (1/(n:ℝ)^2)) = 1/n := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h := zero_lt_one.trans_le hn'
  rw [max_eq_left (one_div_le_one_div_of_le h (by nlinarith))]
  exact min_eq_right ((div_le_iff₀ h).mpr (by linarith))

/-- No positive universal IV.5 constant suffices under the marginal
interpretation, even for one known, smooth, i.i.d. experiment per
proposed constant, kept fixed as n increases. -/
theorem no_marginal_target {C : ℝ} (hC : 0 < C) :
    ∃ τ δ : ℝ, 0 < δ ∧ τ^2 + δ^2 = 1 ∧
      ∀ᶠ n : ℕ in atTop,
        projectedMinimaxRisk (X := fun _ : Unit => Row) (fun _ => n) (fun _ => 1)
          (Metric.closedBall 0 1) (samples τ δ n) (ContinuousLinearMap.id ℝ (E 1)) <
        ENNReal.ofReal (C * min (1:ℝ) (max (1/n) (1/(n:ℝ)^2))) := by
  obtain ⟨τ,δ,hδ,he,hv⟩ := regular_small hC
  refine ⟨τ,δ,hδ,he,?_⟩
  filter_upwards [hv,eventually_gt_atTop (0:ℕ)] with n hn hn'
  rw [target_eq,unit_rate hn',← mul_div_assoc,mul_one]
  exact hn

/-- In the singular case the design itself is the error, and the
private rate for that single fixed model is O(n⁻²). -/
theorem singular_upper (hn : 0 < n) :
    risk 1 0 n ≤ ENNReal.ofReal (128/(9*(n:ℝ)^2)) := by
  refine le_trans (achieves 1 (δ := 0) (by rw [truncated_zero]; norm_num) hn).minimax_le ?_
  rw [truncated_zero,error]
  apply le_of_eq
  congr 1
  field_simp
  ring

end CorrelatedRegression
end FormalDP
end
