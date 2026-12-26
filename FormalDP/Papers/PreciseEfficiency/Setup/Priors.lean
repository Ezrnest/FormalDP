import FormalDP.Statistics.VanTrees.Moments
import Mathlib.Analysis.SpecificLimits.Basic
import FormalDP.Statistics.VanTrees.Integration
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import FormalDP.Statistics.VanTrees.Inequality

/-!
# Papers / PreciseEfficiency / Setup / Priors

Smooth priors on rescaled local windows yield matrix and weighted van Trees inequalities.
-/

section

/-! Local windows and the actual rescaled prior for `eq:local-param-set` and
`eq:lower-prior-info`. A legal base prior is an input; its existence and the
private-experiment minimax limit are separate obligations. -/
noncomputable section
open MeasureTheory Filter
open scoped NNReal ENNReal Topology RealInnerProductSpace
namespace FormalDP
variable {p : ℕ}

/-- The manuscript's local parameter set, with the radius in local coordinates. -/
def localParameterWindow (θ₀ : E p) (R τ : ℝ≥0) : Set (E p) :=
  {θ | ∃ u : E p, ‖u‖ ≤ (R : ℝ) ∧ θ = θ₀ + (τ : ℝ)⁻¹ • u}

/-- The original local-coordinate window is exactly the shrinking Euclidean ball. -/
theorem localParameterWindow_iff (θ₀ : E p) (R τ : ℝ≥0) (hτ : τ ≠ 0) (θ : E p) :
    θ ∈ localParameterWindow θ₀ R τ ↔ ‖θ - θ₀‖ ≤ (R : ℝ) / τ := by
  have ht : 0 < (τ : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hτ)
  constructor
  · rintro ⟨u, hu, rfl⟩
    simpa [norm_smul, Real.norm_of_nonneg ht.le, div_eq_inv_mul] using
      mul_le_mul_of_nonneg_left hu (inv_nonneg.mpr ht.le)
  · intro h
    refine ⟨(τ : ℝ) • (θ - θ₀), ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg ht.le]
      nlinarith [(le_div_iff₀ ht).mp h]
    · simp [inv_smul_smul₀ ht.ne']

/-- The entire local window is eventually in the open model domain. -/
theorem localParameterWindow_eventually_subset {U : Set (E p)} (hU : IsOpen U)
    (θ₀ : E p) (hθ₀ : θ₀ ∈ U) (R τ : ℕ → ℝ≥0) (hτ : ∀ᶠ n in atTop, τ n ≠ 0)
    (ht : Tendsto (fun n => (R n : ℝ) / τ n) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, localParameterWindow θ₀ (R n) (τ n) ⊆ U := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hU θ₀ hθ₀
  filter_upwards [ht.eventually_lt_const hε, hτ] with n hn hτn
  intro θ hθ
  apply hb
  rw [Metric.mem_ball, dist_eq_norm]
  exact ((localParameterWindow_iff θ₀ (R n) (τ n) hτn θ).mp hθ).trans_lt hn

/-- A density supported in the unit coordinate cube has Euclidean support radius √p. -/
theorem prior_support_norm_le_sqrt (ρ : E p → ℝ≥0)
    (hs : ∀ θ ∈ tsupport (fun θ => (ρ θ : ℝ)), ∀ i, |θ i| ≤ 1) :
    ∀ θ ∈ tsupport (fun θ => (ρ θ : ℝ)), ‖θ‖ ≤ Real.sqrt p := by
  intro θ hθ
  apply (Real.le_sqrt (norm_nonneg _) (Nat.cast_nonneg p)).mpr
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    ∑ i, (θ i)^2 ≤ ∑ _i : Fin p, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
      nlinarith [hs θ hθ i, abs_nonneg (θ i), sq_abs (θ i)]
    _ = p := by simp

/-- The actual affine prior lies in the local window whenever r times the base radius is ≤R. -/
theorem affinePriorDensity_support_window (ρ : E p → ℝ≥0) (B : ℝ)
    (hs : ∀ θ ∈ tsupport (fun θ => (ρ θ : ℝ)), ‖θ‖ ≤ B)
    (θ₀ : E p) (r R τ : ℝ≥0) (hr : r ≠ 0) (hτ : τ ≠ 0)
    (hR : (r : ℝ) * B ≤ R) :
    tsupport (fun θ => (affinePriorDensity ρ θ₀ (r / τ) (div_ne_zero hr hτ) θ : ℝ)) ⊆
      localParameterWindow θ₀ R τ := by
  intro θ hθ
  rw [localParameterWindow_iff θ₀ R τ hτ]
  have h := affinePriorDensity_support_radius ρ B hs θ₀ (r / τ) (div_ne_zero hr hτ) θ hθ
  apply h.trans
  simp only [NNReal.coe_div]
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hR τ.coe_nonneg

/-- Exact normalized information for the actual scale r/τ, with no asymptotic approximation. -/
theorem affinePriorScore_normalized_fisher (ρ : E p → ℝ≥0) (hρ : Measurable ρ)
    (s : Score (volume.withDensity (fun θ => (ρ θ : ℝ≥0∞))) p)
    (θ₀ : E p) (r τ : ℝ≥0) (hr : r ≠ 0) (hτ : τ ≠ 0) :
    ((τ : ℝ)⁻¹ ^ 2) • operatorMatrix p
      (fisherInformation (affinePriorScore ρ hρ s θ₀ (r / τ) (div_ne_zero hr hτ))) =
      ((r : ℝ)⁻¹ ^ 2) • operatorMatrix p (fisherInformation s) := by
  rw [affinePriorScore_fisher, smul_smul]
  congr 1
  have ht : (τ : ℝ) ≠ 0 := by exact_mod_cast hτ
  simp only [NNReal.coe_div, inv_div, div_pow, inv_pow]
  field_simp

/-- Divergence of the local prior radius makes its normalized actual Fisher vanish. -/
theorem affinePriorScore_normalized_fisher_tendsto (ρ : E p → ℝ≥0) (hρ : Measurable ρ)
    (s : Score (volume.withDensity (fun θ => (ρ θ : ℝ≥0∞))) p)
    (θ₀ : E p) (r τ : ℕ → ℝ≥0) (hr : ∀ n, r n ≠ 0) (hτ : ∀ n, τ n ≠ 0)
    (ht : Tendsto (fun n => (r n : ℝ)) atTop atTop) :
    Tendsto (fun n => ((τ n : ℝ)⁻¹ ^ 2) • operatorMatrix p
      (fisherInformation (affinePriorScore ρ hρ s θ₀ (r n / τ n)
        (div_ne_zero (hr n) (hτ n))))) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n => ((r n : ℝ)⁻¹ ^ 2) •
      operatorMatrix p (fisherInformation s)) atTop (𝓝 0) := by
    simpa using ((tendsto_inv_atTop_zero.comp ht).pow 2).smul_const
      (operatorMatrix p (fisherInformation s))
  exact hlim.congr fun n => (affinePriorScore_normalized_fisher ρ hρ s θ₀
    (r n) (τ n) (hr n) (hτ n)).symm

/-- The manuscript's cube radius is positive in positive parameter dimension. -/
theorem localPrior_radius_ne_zero (hp : p ≠ 0) (R : ℝ≥0) (hR : R ≠ 0) :
    R / NNReal.sqrt (p : ℝ≥0) ≠ 0 := by
  apply div_ne_zero hR
  simpa using hp

/-- The cube-supported prior with r=R/√p is supported in the exact manuscript window. -/
theorem affinePriorDensity_cube_support (hp : p ≠ 0) (ρ : E p → ℝ≥0)
    (hs : ∀ θ ∈ tsupport (fun θ => (ρ θ : ℝ)), ∀ i, |θ i| ≤ 1)
    (θ₀ : E p) (R τ : ℝ≥0) (hR : R ≠ 0) (hτ : τ ≠ 0) :
    tsupport (fun θ => (affinePriorDensity ρ θ₀ (R / NNReal.sqrt (p : ℝ≥0) / τ)
      (div_ne_zero (localPrior_radius_ne_zero hp R hR) hτ) θ : ℝ)) ⊆
      localParameterWindow θ₀ R τ := by
  apply affinePriorDensity_support_window ρ (Real.sqrt p) (prior_support_norm_le_sqrt ρ hs)
    θ₀ (R / NNReal.sqrt (p : ℝ≥0)) R τ (localPrior_radius_ne_zero hp R hR) hτ
  have hp' : Real.sqrt (p : ℝ) ≠ 0 := by simp [hp]
  simp [NNReal.coe_div, Real.coe_sqrt, hp']

/-- Exact dimensional version of `eq:lower-prior-info`: Jπ=p τ² R⁻² Jφ. -/
theorem affinePriorScore_cube_fisher (hp : p ≠ 0) (ρ : E p → ℝ≥0) (hρ : Measurable ρ)
    (s : Score (volume.withDensity (fun θ => (ρ θ : ℝ≥0∞))) p)
    (θ₀ : E p) (R τ : ℝ≥0) (hR : R ≠ 0) (hτ : τ ≠ 0) :
    operatorMatrix p (fisherInformation (affinePriorScore ρ hρ s θ₀
      (R / NNReal.sqrt (p : ℝ≥0) / τ)
      (div_ne_zero (localPrior_radius_ne_zero hp R hR) hτ))) =
      ((p : ℝ) * (τ : ℝ)^2 * (R : ℝ)⁻¹ ^ 2) •
        operatorMatrix p (fisherInformation s) := by
  rw [affinePriorScore_fisher]
  congr 1
  simp only [NNReal.coe_div, Real.coe_sqrt, NNReal.coe_natCast, inv_div, div_pow,
    Real.sq_sqrt (Nat.cast_nonneg p), div_div, NNReal.coe_mul, mul_pow]
  ring

/-- In the manuscript's R parameterization the normalized information is exactly p R⁻² Jφ. -/
theorem affinePriorScore_cube_normalized_fisher (hp : p ≠ 0)
    (ρ : E p → ℝ≥0) (hρ : Measurable ρ)
    (s : Score (volume.withDensity (fun θ => (ρ θ : ℝ≥0∞))) p)
    (θ₀ : E p) (R τ : ℝ≥0) (hR : R ≠ 0) (hτ : τ ≠ 0) :
    ((τ : ℝ)⁻¹ ^ 2) • operatorMatrix p (fisherInformation (affinePriorScore ρ hρ s θ₀
      (R / NNReal.sqrt (p : ℝ≥0) / τ)
      (div_ne_zero (localPrior_radius_ne_zero hp R hR) hτ))) =
      ((p : ℝ) * (R : ℝ)⁻¹ ^ 2) • operatorMatrix p (fisherInformation s) := by
  rw [affinePriorScore_normalized_fisher ρ hρ s θ₀
    (R / NNReal.sqrt (p : ℝ≥0)) τ (localPrior_radius_ne_zero hp R hR) hτ]
  congr 1
  simp [Real.coe_sqrt, inv_pow, Real.sq_sqrt, div_eq_mul_inv, mul_pow]

/-- The actual cube-prior information divided by τ² vanishes whenever R tends to infinity. -/
theorem affinePriorScore_cube_normalized_fisher_tendsto (hp : p ≠ 0)
    (ρ : E p → ℝ≥0) (hρ : Measurable ρ)
    (s : Score (volume.withDensity (fun θ => (ρ θ : ℝ≥0∞))) p)
    (θ₀ : E p) (R τ : ℕ → ℝ≥0) (hR : ∀ n, R n ≠ 0) (hτ : ∀ n, τ n ≠ 0)
    (ht : Tendsto (fun n => (R n : ℝ)) atTop atTop) :
    Tendsto (fun n => ((τ n : ℝ)⁻¹ ^ 2) • operatorMatrix p
      (fisherInformation (affinePriorScore ρ hρ s θ₀ (R n / NNReal.sqrt (p : ℝ≥0) / τ n)
        (div_ne_zero (localPrior_radius_ne_zero hp (R n) (hR n)) (hτ n))))) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n => ((p : ℝ) * (R n : ℝ)⁻¹ ^ 2) •
      operatorMatrix p (fisherInformation s)) atTop (𝓝 0) := by
    simpa using (((tendsto_inv_atTop_zero.comp ht).pow 2).const_mul (p : ℝ)).smul_const
      (operatorMatrix p (fisherInformation s))
  exact hlim.congr fun n => (affinePriorScore_cube_normalized_fisher hp ρ hρ s θ₀
    (R n) (τ n) (hR n) (hτ n)).symm

/-- A total scale for sequences: invalid initial radii use the unchanged base scale.
For p>0 and positive R,τ this is exactly the manuscript's R/(√p τ). -/
def localPriorScale (p : ℕ) (R τ : ℝ≥0) : ℝ≥0 :=
  if p = 0 ∨ R = 0 ∨ τ = 0 then 1 else R / NNReal.sqrt (p : ℝ≥0) / τ

/-- The total scale always defines an actual density, including zero initial budgets. -/
theorem localPriorScale_ne_zero (p : ℕ) (R τ : ℝ≥0) : localPriorScale p R τ ≠ 0 := by
  unfold localPriorScale
  split_ifs with h
  · norm_num
  · push Not at h
    exact div_ne_zero (localPrior_radius_ne_zero h.1 R h.2.1) h.2.2

/-- Diverging radius and normalization ensure that exceptional initial terms disappear. -/
theorem localPrior_eventually_positive (R τ : ℕ → ℝ≥0)
    (hR : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (hτ : Tendsto (fun n => (τ n : ℝ)) atTop atTop) :
    ∀ᶠ n in atTop, R n ≠ 0 ∧ τ n ≠ 0 := by
  filter_upwards [hR.eventually_gt_atTop 0, hτ.eventually_gt_atTop 0] with n hn ht
  exact ⟨by exact_mod_cast hn.ne', by exact_mod_cast ht.ne'⟩

/-- The total prior sequence is supported in the original local windows eventually. -/
theorem localPriorScale_eventually_support_window (hp : p ≠ 0) (ρ : E p → ℝ≥0)
    (hs : ∀ θ ∈ tsupport (fun θ => (ρ θ : ℝ)), ∀ i, |θ i| ≤ 1)
    (θ₀ : E p) (R τ : ℕ → ℝ≥0)
    (hR : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (hτ : Tendsto (fun n => (τ n : ℝ)) atTop atTop) :
    ∀ᶠ n in atTop,
      tsupport (fun θ => (affinePriorDensity ρ θ₀ (localPriorScale p (R n) (τ n))
        (localPriorScale_ne_zero p (R n) (τ n)) θ : ℝ)) ⊆
      localParameterWindow θ₀ (R n) (τ n) := by
  filter_upwards [localPrior_eventually_positive R τ hR hτ] with n hn
  simpa only [localPriorScale, hp, hn.1, hn.2, or_self, if_false] using
    affinePriorDensity_cube_support hp ρ hs θ₀ (R n) (τ n) hn.1 hn.2

/-- The normalized actual prior information vanishes with arbitrary initial zero budgets. -/
theorem localPriorScale_normalized_fisher_tendsto (hp : p ≠ 0)
    (ρ : E p → ℝ≥0) (hρ : Measurable ρ)
    (s : Score (volume.withDensity (fun θ => (ρ θ : ℝ≥0∞))) p)
    (θ₀ : E p) (R τ : ℕ → ℝ≥0)
    (hR : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (hτ : Tendsto (fun n => (τ n : ℝ)) atTop atTop) :
    Tendsto (fun n => ((τ n : ℝ)⁻¹ ^ 2) • operatorMatrix p
      (fisherInformation (affinePriorScore ρ hρ s θ₀ (localPriorScale p (R n) (τ n))
        (localPriorScale_ne_zero p (R n) (τ n))))) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n => ((p : ℝ) * (R n : ℝ)⁻¹ ^ 2) •
      operatorMatrix p (fisherInformation s)) atTop (𝓝 0) := by
    simpa using (((tendsto_inv_atTop_zero.comp hR).pow 2).const_mul (p : ℝ)).smul_const
      (operatorMatrix p (fisherInformation s))
  apply hlim.congr'
  filter_upwards [localPrior_eventually_positive R τ hR hτ] with n hn
  have he : (⟨localPriorScale p (R n) (τ n), localPriorScale_ne_zero p (R n) (τ n)⟩ :
      {c : ℝ≥0 // c ≠ 0}) =
      ⟨R n / NNReal.sqrt (p : ℝ≥0) / τ n,
        div_ne_zero (localPrior_radius_ne_zero hp (R n) hn.1) hn.2⟩ := by
    apply Subtype.ext
    simp [localPriorScale, hp, hn.1, hn.2]
  have hf := congrArg (fun c : {c : ℝ≥0 // c ≠ 0} =>
    fisherInformation (affinePriorScore ρ hρ s θ₀ c.val c.property)) he
  exact (affinePriorScore_cube_normalized_fisher hp ρ hρ s θ₀
    (R n) (τ n) hn.1 hn.2).symm.trans
      (congrArg (fun H : E p →L[ℝ] E p => ((τ n : ℝ)⁻¹ ^ 2) • operatorMatrix p H) hf.symm)
end FormalDP
end

end

section

/-! Construction of legal smooth priors for `lem:matrix-van-trees` and
`subsec:matrix-local-lower`. Squaring a compact smooth bump controls its Fisher
energy; integration by parts proves positive definiteness. -/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace NNReal ENNReal Topology
namespace FormalDP
variable {p : ℕ}

/-- A compact genuine prior cannot have a nonzero Fisher null direction. -/
theorem compactPrior_fisher_posDef (ρ : E p → ℝ≥0) (hρ : Measurable ρ)
    [IsProbabilityMeasure (volume.withDensity (fun θ => (ρ θ : ℝ≥0∞)))]
    (hc : HasCompactSupport (fun θ => (ρ θ : ℝ)))
    (r : Score (volume.withDensity (fun θ => (ρ θ : ℝ≥0∞))) p)
    (hd : ∀ θ b, HasLineDerivAt ℝ (fun t => (ρ t : ℝ))
      ((ρ θ : ℝ) * ⟪r.toFun θ, b⟫) θ b) :
    (operatorMatrix p (fisherInformation r)).PosDef := by
  rw [operatorMatrix_posDef_iff]
  refine ⟨fisherInformation_selfAdjoint r, fun b hb => ?_⟩
  have hn := (fisherInformation_positiveSemidefinite r).2 b
  by_contra h
  have hz := (fisherInformation_quadratic_eq_zero_iff r b).mp
    (le_antisymm (le_of_not_gt h) hn)
  have hm := prior_neg_parameter_score_moment ρ hρ r
    (compactPrior_parameter_memLp ρ hρ hc) hd b b
  have hzero : (∫ θ, ⟪-θ, b⟫ * ⟪r.toFun θ, b⟫
      ∂volume.withDensity (fun θ => (ρ θ : ℝ≥0∞))) = 0 := by
    calc
      _ = ∫ _ : E p, (0 : ℝ) ∂volume.withDensity (fun θ => (ρ θ : ℝ≥0∞)) := by
        apply integral_congr_ae
        filter_upwards [hz] with θ hθ
        simp [hθ]
      _ = 0 := integral_zero _ _
  exact hb (inner_self_eq_zero.mp (hm.symm.trans hzero))

/-- Positive definiteness of the canonical C1 prior Fisher follows from its other hypotheses. -/
theorem compactC1Prior_fisher_posDef (ρ : E p → ℝ≥0)
    [IsProbabilityMeasure (volume.withDensity (fun θ => (ρ θ : ℝ≥0∞)))]
    (hc : ContDiff ℝ 1 (fun θ => (ρ θ : ℝ)))
    (hs : HasCompactSupport (fun θ => (ρ θ : ℝ)))
    (hI : Integrable (fun θ => ‖gradient (fun x => (ρ x : ℝ)) θ‖^2 / (ρ θ : ℝ)) volume) :
    (operatorMatrix p (fisherInformation (c1PriorScore ρ hc hI))).PosDef :=
  compactPrior_fisher_posDef ρ (measurable_coe_nnreal_real_iff.mp hc.continuous.measurable)
    hs (c1PriorScore ρ hc hI) (prior_gradient_lineDeriv ρ _ (priorLogScore_hasGradient ρ hc))

/-- A nonnegative multiple of a squared bump. -/
def squaredPriorDensity (f : E p → ℝ) (k : ℝ≥0) (θ : E p) : ℝ≥0 :=
  ⟨(k : ℝ) * (f θ)^2, mul_nonneg k.coe_nonneg (sq_nonneg _)⟩

/-- Squaring and multiplying preserve smoothness at every finite or infinite order. -/
theorem squaredPriorDensity_contDiff (f : E p → ℝ) (k : ℝ≥0) {n : ℕ∞}
    (hf : ContDiff ℝ n f) : ContDiff ℝ n (fun θ => (squaredPriorDensity f k θ : ℝ)) :=
  contDiff_const.mul (hf.pow 2)

/-- Squaring introduces no new support points. -/
theorem squaredPriorDensity_tsupport_subset (f : E p → ℝ) (k : ℝ≥0) :
    tsupport (fun θ => (squaredPriorDensity f k θ : ℝ)) ⊆ tsupport f := by
  exact tsupport_comp_subset (g := fun x : ℝ => (k : ℝ) * x^2) (by simp) f

/-- Compact support is inherited by the squared density. -/
theorem squaredPriorDensity_hasCompactSupport (f : E p → ℝ) (k : ℝ≥0)
    (hs : HasCompactSupport f) :
    HasCompactSupport (fun θ => (squaredPriorDensity f k θ : ℝ)) :=
  hs.of_isClosed_subset (isClosed_tsupport _) (squaredPriorDensity_tsupport_subset f k)

/-- Exact gradient of the squared density, including zeros of the bump. -/
theorem squaredPriorDensity_hasGradient (f : E p → ℝ) (k : ℝ≥0)
    (hf : ContDiff ℝ 1 f) (θ : E p) :
    HasGradientAt (fun x => (squaredPriorDensity f k x : ℝ))
      ((2 * (k : ℝ) * f θ) • gradient f θ) θ := by
  have h := ((hf.differentiable (by norm_num) θ).hasFDerivAt.pow 2).const_mul (k : ℝ)
  rw [hasGradientAt_iff_hasFDerivAt]
  convert! h using 1
  ext b
  simp [gradient,
    mul_comm, mul_left_comm, mul_assoc]

/-- The potentially singular Fisher integrand is bounded by a compact smooth energy. -/
theorem squaredPriorDensity_energy_le (f : E p → ℝ) (k : ℝ≥0)
    (hf : ContDiff ℝ 1 f) (θ : E p) :
    ‖gradient (fun x => (squaredPriorDensity f k x : ℝ)) θ‖^2 /
      (squaredPriorDensity f k θ : ℝ) ≤ 4 * (k : ℝ) * ‖gradient f θ‖^2 := by
  rw [(squaredPriorDensity_hasGradient f k hf θ).gradient]
  change ‖(2 * (k : ℝ) * f θ) • gradient f θ‖^2 / ((k : ℝ) * (f θ)^2) ≤ _
  by_cases hk : k = 0
  · simp [hk]
  by_cases hz : f θ = 0
  · simp [hz]
    positivity
  · have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp
    nlinarith

/-- Compact C1 bumps have integrable squared gradient, in every finite dimension. -/
theorem compactC1_gradient_energy_integrable (f : E p → ℝ)
    (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) :
    Integrable (fun θ => ‖gradient f θ‖^2) volume := by
  have hg : Continuous (gradient f) :=
    (InnerProductSpace.toDual ℝ (E p)).symm.continuous.comp (hf.continuous_fderiv (by norm_num))
  have hgs : HasCompactSupport (gradient f) :=
    (hs.fderiv ℝ).comp_left (g := (InnerProductSpace.toDual ℝ (E p)).symm) (map_zero _)
  exact (hg.norm.fun_pow 2).integrable_of_hasCompactSupport
    (hgs.comp_left (g := fun x : E p => ‖x‖^2) (by simp))

/-- Squaring a compact C1 bump gives finite actual Fisher energy without boundary assumptions. -/
theorem squaredPriorDensity_finiteEnergy (f : E p → ℝ) (k : ℝ≥0)
    (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) :
    Integrable (fun θ => ‖gradient (fun x => (squaredPriorDensity f k x : ℝ)) θ‖^2 /
      (squaredPriorDensity f k θ : ℝ)) volume := by
  have hq := squaredPriorDensity_contDiff f k hf
  have hg : Continuous (gradient (fun x => (squaredPriorDensity f k x : ℝ))) :=
    (InnerProductSpace.toDual ℝ (E p)).symm.continuous.comp (hq.continuous_fderiv (by norm_num))
  apply ((compactC1_gradient_energy_integrable f hf hs).const_mul (4 * (k : ℝ))).mono'
    ((hg.norm.fun_pow 2).measurable.div hq.continuous.measurable).aestronglyMeasurable
  filter_upwards [] with θ
  rw [Pi.div_apply, Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (squaredPriorDensity f k θ).coe_nonneg)]
  exact squaredPriorDensity_energy_le f k hf θ

/-- A nonzero compact continuous bump has a finite strictly positive squared mass. -/
theorem compactBump_squared_mass_pos (f : E p → ℝ) (hf : Continuous f)
    (hs : HasCompactSupport f) (θ : E p) (hθ : f θ ≠ 0) :
    0 < ∫ x, (f x)^2 := by
  exact integral_pos_of_integrable_nonneg_nonzero (hf.fun_pow 2)
    ((hf.fun_pow 2).integrable_of_hasCompactSupport
      (hs.comp_left (g := fun x : ℝ => x^2) (by simp)))
    (fun _ => sq_nonneg _) (pow_ne_zero 2 hθ)

/-- Normalize a squared bump using its actual integral. -/
def normalizedBumpDensity (f : E p → ℝ) : E p → ℝ≥0 :=
  squaredPriorDensity f (Real.toNNReal (∫ x, (f x)^2)⁻¹)

/-- The normalized squared bump has total probability one. -/
theorem normalizedBumpDensity_probability (f : E p → ℝ) (hf : Continuous f)
    (hs : HasCompactSupport f) (θ : E p) (hθ : f θ ≠ 0) :
    IsProbabilityMeasure (volume.withDensity (fun x => (normalizedBumpDensity f x : ℝ≥0∞))) := by
  have hm := compactBump_squared_mass_pos f hf hs θ hθ
  have hi : Integrable (fun x => (f x)^2) volume :=
    (hf.fun_pow 2).integrable_of_hasCompactSupport (hs.comp_left (g := fun x : ℝ => x^2) (by simp))
  have hk : (Real.toNNReal (∫ x, (f x)^2)⁻¹ : ℝ) = (∫ x, (f x)^2)⁻¹ := by
    rw [Real.coe_toNNReal _ (inv_nonneg.mpr hm.le)]
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    lintegral_coe_eq_integral _ (hi.const_mul _)]
  change ENNReal.ofReal (∫ x, (Real.toNNReal (∫ x, (f x)^2)⁻¹ : ℝ) * (f x)^2) = 1
  rw [hk, integral_const_mul, inv_mul_cancel₀ hm.ne', ENNReal.ofReal_one]

/-- A legal smooth prior, with analytic hypotheses proved by its constructor. -/
structure SmoothPrior (p : ℕ) where
  density : E p → ℝ≥0
  smooth : ContDiff ℝ (⊤ : ℕ∞) (fun θ => (density θ : ℝ))
  compact : HasCompactSupport (fun θ => (density θ : ℝ))
  probability : IsProbabilityMeasure (volume.withDensity (fun θ => (density θ : ℝ≥0∞)))
  finiteEnergy : Integrable
    (fun θ => ‖gradient (fun x => (density x : ℝ)) θ‖^2 / (density θ : ℝ)) volume

namespace SmoothPrior
instance (π : SmoothPrior p) :
    IsProbabilityMeasure (volume.withDensity (fun θ => (π.density θ : ℝ≥0∞))) := π.probability

/-- Canonical score of a constructed smooth probability prior. -/
def score (π : SmoothPrior p) :
    Score (volume.withDensity (fun θ => (π.density θ : ℝ≥0∞))) p :=
  c1PriorScore π.density (π.smooth.of_le (by simp)) π.finiteEnergy

/-- Every constructed smooth prior has positive-definite Fisher information. -/
theorem fisher_posDef (π : SmoothPrior p) :
    (operatorMatrix p (fisherInformation π.score)).PosDef :=
  compactC1Prior_fisher_posDef π.density _ π.compact π.finiteEnergy

/-- An actual normalized square of any nonzero smooth compact bump. -/
def ofBump (f : E p → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f)
    (θ : E p) (hθ : f θ ≠ 0) : SmoothPrior p where
  density := normalizedBumpDensity f
  smooth := squaredPriorDensity_contDiff f _ hf
  compact := squaredPriorDensity_hasCompactSupport f _ hs
  probability := normalizedBumpDensity_probability f hf.continuous hs θ hθ
  finiteEnergy := squaredPriorDensity_finiteEnergy f _ (hf.of_le (by simp)) hs

/-- The normalized construction preserves any prescribed support neighborhood. -/
theorem ofBump_tsupport_subset (f : E p → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hs : HasCompactSupport f) (θ : E p) (hθ : f θ ≠ 0) :
    tsupport (fun x => ((ofBump f hf hs θ hθ).density x : ℝ)) ⊆ tsupport f :=
  squaredPriorDensity_tsupport_subset f _

/-- Measurability of the density is automatic from smoothness. -/
theorem measurable (π : SmoothPrior p) : Measurable π.density :=
  measurable_coe_nnreal_real_iff.mp π.smooth.continuous.measurable

/-- A smooth prior remains a legal smooth prior after any positive affine rescaling. -/
def affine (π : SmoothPrior p) (θ₀ : E p) (c : ℝ≥0) (hc : c ≠ 0) : SmoothPrior p where
  density := affinePriorDensity π.density θ₀ c hc
  smooth := affinePriorDensity_contDiff π.density π.smooth θ₀ c hc
  compact := affinePriorDensity_hasCompactSupport π.density π.compact θ₀ c hc
  probability := affinePriorDensity_probability π.density π.measurable θ₀ c hc
  finiteEnergy := affinePriorDensity_finiteEnergy π.density
    (π.smooth.of_le (by simp)) π.finiteEnergy θ₀ c hc

/-- The score of the constructed affine prior is its genuine transported logarithmic gradient. -/
theorem affine_score (π : SmoothPrior p) (θ₀ : E p) (c : ℝ≥0) (hc : c ≠ 0) :
    (π.affine θ₀ c hc).score = affinePriorScore π.density π.measurable π.score θ₀ c hc :=
  affinePriorDensity_c1Score π.density (π.smooth.of_le (by simp)) π.finiteEnergy θ₀ c hc

/-- The actual Fisher matrix of the constructed affine prior obeys the exact scaling law. -/
theorem affine_fisher (π : SmoothPrior p) (θ₀ : E p) (c : ℝ≥0) (hc : c ≠ 0) :
    operatorMatrix p (fisherInformation (π.affine θ₀ c hc).score) =
      ((c : ℝ)⁻¹ ^ 2) • operatorMatrix p (fisherInformation π.score) :=
  affinePriorDensity_c1Fisher π.density (π.smooth.of_le (by simp)) π.finiteEnergy θ₀ c hc

/-- A total sequence of legal local priors, also at initial zero radii or budgets. -/
def localSequence (π : SmoothPrior p) (θ₀ : E p) (R τ : ℕ → ℝ≥0) (n : ℕ) : SmoothPrior p :=
  π.affine θ₀ (localPriorScale p (R n) (τ n)) (localPriorScale_ne_zero p (R n) (τ n))

/-- The constructed local priors have vanishing normalized actual canonical Fisher. -/
theorem localSequence_fisher_tendsto (π : SmoothPrior p) (hp : p ≠ 0)
    (θ₀ : E p) (R τ : ℕ → ℝ≥0)
    (hR : Filter.Tendsto (fun n => (R n : ℝ)) Filter.atTop Filter.atTop)
    (hτ : Filter.Tendsto (fun n => (τ n : ℝ)) Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n => ((τ n : ℝ)⁻¹ ^ 2) •
      operatorMatrix p (fisherInformation (π.localSequence θ₀ R τ n).score))
      Filter.atTop (𝓝 0) := by
  have hlim := localPriorScale_normalized_fisher_tendsto hp π.density π.measurable
    π.score θ₀ R τ hR hτ
  exact hlim.congr fun n => congrArg
    (fun J : Matrix (Fin p) (Fin p) ℝ => ((τ n : ℝ)⁻¹ ^ 2) • J)
    ((affinePriorScore_fisher π.density π.measurable π.score θ₀
      (localPriorScale p (R n) (τ n)) (localPriorScale_ne_zero p (R n) (τ n))).trans
      (π.affine_fisher θ₀ (localPriorScale p (R n) (τ n))
        (localPriorScale_ne_zero p (R n) (τ n))).symm)

/-- A cube-supported base gives local priors supported in the original windows eventually. -/
theorem localSequence_support_window (π : SmoothPrior p) (hp : p ≠ 0)
    (hs : ∀ θ ∈ tsupport (fun θ => (π.density θ : ℝ)), ∀ i, |θ i| ≤ 1)
    (θ₀ : E p) (R τ : ℕ → ℝ≥0)
    (hR : Filter.Tendsto (fun n => (R n : ℝ)) Filter.atTop Filter.atTop)
    (hτ : Filter.Tendsto (fun n => (τ n : ℝ)) Filter.atTop Filter.atTop) :
    ∀ᶠ n in Filter.atTop,
      tsupport (fun θ => ((π.localSequence θ₀ R τ n).density θ : ℝ)) ⊆
        localParameterWindow θ₀ (R n) (τ n) :=
  localPriorScale_eventually_support_window hp π.density hs θ₀ R τ hR hτ
end SmoothPrior

/-- Legal smooth priors exist inside every neighborhood of every parameter point. -/
theorem exists_smoothPrior_supported {U : Set (E p)} {θ₀ : E p} (hU : U ∈ 𝓝 θ₀) :
    ∃ π : SmoothPrior p, tsupport (fun θ => (π.density θ : ℝ)) ⊆ U := by
  obtain ⟨f, hfs, hfc, hfd, _, hf0⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) hU
  have hn : f θ₀ ≠ 0 := by rw [hf0]; norm_num
  exact ⟨SmoothPrior.ofBump f hfd hfc θ₀ hn,
    (SmoothPrior.ofBump_tsupport_subset f hfd hfc θ₀ hn).trans hfs⟩

/-- A legal smooth base prior in the unit cube exists, with no dimension restriction. -/
theorem exists_smoothPrior_unitCube (p : ℕ) :
    ∃ π : SmoothPrior p,
      ∀ θ ∈ tsupport (fun θ => (π.density θ : ℝ)), ∀ i, |θ i| ≤ 1 := by
  obtain ⟨π, hπ⟩ := exists_smoothPrior_supported (p := p)
    (Metric.closedBall_mem_nhds (0 : E p) (by norm_num : (0 : ℝ) < 1))
  refine ⟨π, fun θ hθ i => ?_⟩
  have hn : ‖θ‖ ≤ 1 := by simpa using hπ hθ
  simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le θ i).trans hn

/-- Complete local-prior existence for the lower-bound proof: every term is a legal smooth
probability prior with positive-definite Fisher; support is eventually in the true local
window and parameter domain, and the normalized canonical Fisher tends to zero. -/
theorem exists_localSmoothPriors (hp : p ≠ 0) {U : Set (E p)} (hU : IsOpen U)
    (θ₀ : E p) (hθ₀ : θ₀ ∈ U) (R τ : ℕ → ℝ≥0)
    (hR : Filter.Tendsto (fun n => (R n : ℝ)) Filter.atTop Filter.atTop)
    (hτ : Filter.Tendsto (fun n => (τ n : ℝ)) Filter.atTop Filter.atTop)
    (hlocal : Filter.Tendsto (fun n => (R n : ℝ) / τ n) Filter.atTop (𝓝 0)) :
    ∃ π : ℕ → SmoothPrior p,
      (∀ n, (operatorMatrix p (fisherInformation (π n).score)).PosDef) ∧
      (∀ᶠ n in Filter.atTop,
        tsupport (fun θ => ((π n).density θ : ℝ)) ⊆ localParameterWindow θ₀ (R n) (τ n) ∧
        localParameterWindow θ₀ (R n) (τ n) ⊆ U) ∧
      Filter.Tendsto (fun n => ((τ n : ℝ)⁻¹ ^ 2) •
        operatorMatrix p (fisherInformation (π n).score)) Filter.atTop (𝓝 0) := by
  obtain ⟨π, hs⟩ := exists_smoothPrior_unitCube p
  refine ⟨π.localSequence θ₀ R τ, fun n => (π.localSequence θ₀ R τ n).fisher_posDef, ?_,
    π.localSequence_fisher_tendsto hp θ₀ R τ hR hτ⟩
  have hwindow := localParameterWindow_eventually_subset hU θ₀ hθ₀ R τ
    ((localPrior_eventually_positive R τ hR hτ).mono fun _ h => h.2) hlocal
  filter_upwards [π.localSequence_support_window hp hs θ₀ R τ hR hτ, hwindow] with n hn hw
  exact ⟨hn, hw⟩
end FormalDP
end

end

section

/-! Constructed smooth priors in support-only DQM van Trees.
The prior and total information positive definiteness are derived, not assumed.
Manuscript: `lem:matrix-van-trees`, prior construction in `subsec:matrix-local-lower`. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal RealInnerProductSpace
namespace FormalDP
namespace SmoothPrior
variable {p : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (π : SmoothPrior p) (K : Kernel (E p) X) [IsMarkovKernel K]
    (s : ∀ θ, Score (K θ) p)
    (hm : AEStronglyMeasurable (fun z : E p × X => (s z.1).toFun z.2)
      ((volume.withDensity (fun θ => (π.density θ : ℝ≥0∞))) ⊗ₘ K))
    (htrace : Integrable (fun θ => Matrix.trace (operatorMatrix p (fisherInformation (s θ))))
      (volume.withDensity (fun θ => (π.density θ : ℝ≥0∞))))
local notation "νπ" => volume.withDensity (fun θ => (π.density θ : ℝ≥0∞))
include hm htrace

/-- Prior plus average experiment information is automatically positive definite. -/
theorem totalInformation_posDef :
    (operatorMatrix p (fisherInformation π.score) + averageFisherMatrix K νπ s).PosDef :=
  π.fisher_posDef.add_posSemidef (averageFisherMatrix_posSemidef K s
    (experimentScore_memLp_of_integrable_trace K s hm htrace))

/-- Matrix van Trees for a constructed smooth prior, with no additional information assumption. -/
theorem vanTrees_matrix
    (hD : ∀ θ ∈ tsupport (fun t => (π.density t : ℝ)),
      Nonempty (KernelDQMAt μ K (s θ).toFun θ))
    (T : X → E p) (hT : Measurable T)
    (he : MemLp (fun z : E p × X => T z.2 - z.1) 2 (νπ ⊗ₘ K)) :
    (operatorMatrix p (secondMoment (fun z : E p × X => T z.2 - z.1) he) -
      (operatorMatrix p (fisherInformation π.score) + averageFisherMatrix K νπ s)⁻¹).PosSemidef :=
  supportedDQM_vanTrees_matrix K π.density (π.smooth.of_le (by simp)) π.compact π.finiteEnergy
    s hD hm htrace T hT he (π.totalInformation_posDef K s hm htrace)

/-- Extended weighted van Trees for a constructed smooth prior; no unweighted risk moment
or separate positive-definiteness certificate is required. -/
theorem vanTrees_weighted
    (hD : ∀ θ ∈ tsupport (fun t => (π.density t : ℝ)),
      Nonempty (KernelDQMAt μ K (s θ).toFun θ))
    (T : X → E p) (hT : Measurable T) (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W) :
    ENNReal.ofReal (Matrix.trace (operatorMatrix p W *
      (operatorMatrix p (fisherInformation π.score) + averageFisherMatrix K νπ s)⁻¹)) ≤
      ∫⁻ θ, ∫⁻ x, quadraticLoss W θ (T x) ∂K θ ∂νπ :=
  supportedDQM_vanTrees_weighted K π.density (π.smooth.of_le (by simp)) π.compact π.finiteEnergy
    s hD hm htrace T hT (π.totalInformation_posDef K s hm htrace) W hW
end SmoothPrior
end FormalDP
end

end
