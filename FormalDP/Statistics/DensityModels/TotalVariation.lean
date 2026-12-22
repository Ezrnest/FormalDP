import FormalDP.Statistics.DensityModels.Differentiation
import FormalDP.Probability.TotalVariation

/-!
# Statistics / DensityModels / TotalVariation

Half the L¹ distance of densities gives total variation and its directional expansion.
-/

section

/-! Measurable-set characterization of half the L1 mass of a zero-integral density.
This is the signed-density step in probability TV identification. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem abs_setIntegral_le_half_norm (g : X → ℝ) (hg : Integrable g μ)
    (hzero : ∫ x, g x ∂μ = 0) {A : Set X} (hA : MeasurableSet A) :
    |∫ x in A, g x ∂μ| ≤ (∫ x, ‖g x‖ ∂μ) / 2 := by
  have hz := integral_add_compl hA hg
  rw [hzero] at hz
  have hc : (∫ x in Aᶜ, g x ∂μ) = -(∫ x in A, g x ∂μ) := by linarith
  have ha := norm_integral_le_integral_norm (fun x => g x) (μ := μ.restrict A)
  have hb := norm_integral_le_integral_norm (fun x => g x) (μ := μ.restrict Aᶜ)
  rw [hc, norm_neg] at hb
  have hs := integral_add_compl hA hg.norm
  simp only [Real.norm_eq_abs] at ha hb hs ⊢
  linarith

/-- The nonnegative density set attains the bound. -/
theorem setIntegral_nonnegSet_eq_half_norm (g : X → ℝ) (hg : Integrable g μ)
    (hm : Measurable g) (hzero : ∫ x, g x ∂μ = 0) :
    (∫ x in {x | 0 ≤ g x}, g x ∂μ) = (∫ x, ‖g x‖ ∂μ) / 2 := by
  let A := {x | 0 ≤ g x}
  have hA : MeasurableSet A := measurableSet_le measurable_const hm
  have hp : (∫ x in A, ‖g x‖ ∂μ) = ∫ x in A, g x ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hA] with x hx
    exact Real.norm_of_nonneg hx
  have hn : (∫ x in Aᶜ, ‖g x‖ ∂μ) = -(∫ x in Aᶜ, g x ∂μ) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hA.compl] with x hx
    exact Real.norm_of_nonpos (le_of_lt (lt_of_not_ge hx))
  have hz := integral_add_compl hA hg
  have hs := integral_add_compl hA hg.norm
  rw [hp, hn] at hs
  rw [hzero] at hz
  change (∫ x in A, g x ∂μ) = _
  linarith

/-- Even an almost-everywhere measurable density has a measurable maximizing set. -/
theorem exists_setIntegral_eq_half_norm (g : X → ℝ) (hg : Integrable g μ)
    (hzero : ∫ x, g x ∂μ = 0) :
    ∃ A, MeasurableSet A ∧ (∫ x in A, g x ∂μ) = (∫ x, ‖g x‖ ∂μ) / 2 := by
  let k := hg.aestronglyMeasurable.mk g
  have he : g =ᵐ[μ] k := hg.aestronglyMeasurable.ae_eq_mk
  have hk : Integrable k μ := hg.congr he
  have hm : Measurable k := hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hz : (∫ x, k x ∂μ) = 0 := (integral_congr_ae he.symm).trans hzero
  refine ⟨{x | 0 ≤ k x}, measurableSet_le measurable_const hm, ?_⟩
  calc
    _ = ∫ x in {x | 0 ≤ k x}, k x ∂μ := integral_congr_ae (ae_restrict_of_ae he)
    _ = (∫ x, ‖k x‖ ∂μ) / 2 := setIntegral_nonnegSet_eq_half_norm k hk hm hz
    _ = _ := by
      apply congrArg (fun r : ℝ => r / 2)
      exact integral_congr_ae (he.symm.fun_comp norm)
end FormalDP
end

end

section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem measureReal_withDensity_eq_setIntegral (f : X → ℝ≥0) (hf : AEMeasurable f μ)
    {A : Set X} (hA : MeasurableSet A) :
    (μ.withDensity fun x => f x).real A = ∫ x in A, (f x : ℝ) ∂μ := by
  simpa [NNReal.smul_def, smul_eq_mul] using setIntegral_withDensity_eq_setIntegral_smul₀ hf.restrict (fun _ : X => (1 : ℝ)) hA

theorem probabilityDensity_integrable (f : X → ℝ≥0) (hf : AEMeasurable f μ)
    [IsProbabilityMeasure (μ.withDensity fun x => f x)] : Integrable (fun x => (f x : ℝ)) μ := by
  simpa using (integrable_withDensity_iff_integrable_coe_smul₀ hf).mp
    (integrable_const (1 : ℝ) : Integrable (fun _ : X => (1 : ℝ)) (μ.withDensity fun x => f x))

theorem probabilityDensity_integral_one (f : X → ℝ≥0) (hf : AEMeasurable f μ)
    [IsProbabilityMeasure (μ.withDensity fun x => f x)] : (∫ x, (f x : ℝ) ∂μ) = 1 := by
  simpa using (measureReal_withDensity_eq_setIntegral f hf MeasurableSet.univ).symm

/-- The exact probability convention: TV is half the density L1 distance. -/
theorem probabilityTV_withDensity_eq (f k : X → ℝ≥0)
    (hf : AEMeasurable f μ) (hk : AEMeasurable k μ)
    [IsProbabilityMeasure (μ.withDensity fun x => f x)]
    [IsProbabilityMeasure (μ.withDensity fun x => k x)] :
    probabilityTV (μ.withDensity fun x => f x) (μ.withDensity fun x => k x) =
      ENNReal.ofReal (densityHalfL1 (fun x => (f x : ℝ)) (fun x => (k x : ℝ)) μ) := by
  have hfi := probabilityDensity_integrable f hf
  have hki := probabilityDensity_integrable k hk
  let g : X → ℝ := fun x => (f x : ℝ) - (k x : ℝ)
  have hg : Integrable g μ := hfi.sub hki
  have hz : (∫ x, g x ∂μ) = 0 := by
    rw [integral_sub hfi hki, probabilityDensity_integral_one f hf,
      probabilityDensity_integral_one k hk, sub_self]
  have he : ∀ A, MeasurableSet A →
      (μ.withDensity fun x => f x).real A - (μ.withDensity fun x => k x).real A =
        ∫ x in A, g x ∂μ := by
    intro A hA
    rw [measureReal_withDensity_eq_setIntegral f hf hA,
      measureReal_withDensity_eq_setIntegral k hk hA, integral_sub hfi.integrableOn hki.integrableOn]
  unfold probabilityTV
  apply le_antisymm
  · apply iSup_le
    intro A
    apply iSup_le
    intro hA
    rw [he A hA]
    exact ENNReal.ofReal_le_ofReal (abs_setIntegral_le_half_norm g hg hz hA)
  · obtain ⟨A, hA, ha⟩ := exists_setIntegral_eq_half_norm g hg hz
    apply le_iSup_of_le A
    apply le_iSup_of_le hA
    rw [he A hA, ha, abs_of_nonneg (div_nonneg (integral_nonneg fun _ => norm_nonneg _) (by norm_num))]
    exact le_rfl

/-- Real probability TV has exactly the same half-L1 value. -/
theorem probabilityTV_withDensity_toReal (f k : X → ℝ≥0)
    (hf : AEMeasurable f μ) (hk : AEMeasurable k μ)
    [IsProbabilityMeasure (μ.withDensity fun x => f x)]
    [IsProbabilityMeasure (μ.withDensity fun x => k x)] :
    (probabilityTV (μ.withDensity fun x => f x) (μ.withDensity fun x => k x)).toReal =
      densityHalfL1 (fun x => (f x : ℝ)) (fun x => (k x : ℝ)) μ := by
  rw [probabilityTV_withDensity_eq f k hf hk, ENNReal.toReal_ofReal]
  exact div_nonneg (integral_nonneg fun _ => norm_nonneg _) (by norm_num)

theorem probabilityTV_withDensity_finite (f k : X → ℝ≥0)
    (hf : AEMeasurable f μ) (hk : AEMeasurable k μ)
    [IsProbabilityMeasure (μ.withDensity fun x => f x)]
    [IsProbabilityMeasure (μ.withDensity fun x => k x)] :
    probabilityTV (μ.withDensity fun x => f x) (μ.withDensity fun x => k x) < ∞ := by
  rw [probabilityTV_withDensity_eq f k hf hk]
  exact ENNReal.ofReal_lt_top

/-- Two probability densities admit a common sigma-finite restriction of their
reference measure. Both probability laws remain exactly the same; the ambient
reference need not itself be sigma-finite. -/
theorem probabilityDensities_exists_sigmaFinite_restriction (f g : X → ℝ≥0)
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    [IsProbabilityMeasure (μ.withDensity fun x => f x)]
    [IsProbabilityMeasure (μ.withDensity fun x => g x)] :
    ∃ s : Set X, MeasurableSet s ∧ SigmaFinite (μ.restrict s) ∧
      (μ.restrict s).withDensity (fun x => f x) = μ.withDensity (fun x => f x) ∧
      (μ.restrict s).withDensity (fun x => g x) = μ.withDensity (fun x => g x) := by
  have hi := (probabilityDensity_integrable f hf).add
    (probabilityDensity_integrable g hg)
  obtain ⟨s, hs, hz, hσ⟩ := hi.aefinStronglyMeasurable.exists_set_sigmaFinite
  have hz' : ∀ᵐ x ∂μ, x ∉ s → (f x : ℝ) + (g x : ℝ) = 0 := by
    simpa only [Pi.add_apply, Pi.zero_apply, Set.mem_compl_iff] using
      (ae_restrict_iff' hs.compl).mp hz
  have hlaw (d : X → ℝ≥0) (hd : ∀ᵐ x ∂μ, x ∉ s → d x = 0) :
      (μ.restrict s).withDensity (fun x => d x) = μ.withDensity (fun x => d x) := by
    rw [← withDensity_indicator hs]
    apply withDensity_congr_ae
    filter_upwards [hd] with x hx
    by_cases hxs : x ∈ s
    · simp [hxs]
    · simp [hxs, hx hxs]
  refine ⟨s, hs, hσ, hlaw f ?_, hlaw g ?_⟩
  · filter_upwards [hz'] with x hx
    intro hxs
    apply NNReal.coe_injective
    have := hx hxs
    have := (g x).coe_nonneg
    have := (f x).coe_nonneg
    simp only [NNReal.coe_zero]
    linarith
  · filter_upwards [hz'] with x hx
    intro hxs
    apply NNReal.coe_injective
    have := hx hxs
    have := (g x).coe_nonneg
    have := (f x).coe_nonneg
    simp only [NNReal.coe_zero]
    linarith
end FormalDP
end

end

section

/-! Actual probability-TV derivatives on an open parameter domain,
`prop:directional-envelope-tv`. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ} {U : Set (E p)}

/-- A total parameter path agreeing with the straight line wherever the line is in the domain. -/
def localParameterLine (θ : U) (h : E p) (t : ℝ) : U := by
  classical
  exact if ht : θ.val + t • h ∈ U then ⟨θ.val + t • h, ht⟩ else θ

namespace C1DensityScoreModel
variable (M : C1DensityScoreModel μ U)

theorem localParameterLine_eventually_eq (hU : IsOpen U) (θ : U) (h : E p) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (localParameterLine θ h t).val = θ.val + t • h := by
  have hp : Continuous (fun t : ℝ => θ.val + t • h) := by fun_prop
  have ht : Tendsto (fun t : ℝ => θ.val + t • h) (𝓝 0) (𝓝 θ.val) := by
    simpa using hp.tendsto 0
  filter_upwards [ht.eventually (hU.mem_nhds θ.property)] with t ht
  unfold localParameterLine
  split_ifs with hmem
  · rfl
  · exact (hmem ht).elim

/-- The C1 map agrees with the L1 class of the actual probability density. -/
theorem densityMap_eq_toL1 (θ : U) :
    M.densityMap θ.val =
      (probabilityDensity_integrable (M.density θ.val) (M.measurable_density θ)).toL1
        (fun x => (M.density θ.val x : ℝ)) := by
  apply Lp.ext
  exact (M.densityMap_eq θ).trans
    (probabilityDensity_integrable _ (M.measurable_density θ)).coeFn_toL1.symm

/-- Event-based TV is the norm difference of the model's scalar L1 density map, divided by two. -/
theorem probabilityTV_eq_densityMap_norm (θ κ : U) :
    (probabilityTV (μ.withDensity fun x => M.density θ.val x)
      (μ.withDensity fun x => M.density κ.val x)).toReal =
        ‖M.densityMap θ.val - M.densityMap κ.val‖ / 2 := by
  rw [probabilityTV_withDensity_toReal _ _ (M.measurable_density θ) (M.measurable_density κ),
    densityHalfL1_eq_norm _ _ (probabilityDensity_integrable _ (M.measurable_density θ))
      (probabilityDensity_integrable _ (M.measurable_density κ)),
    ← M.densityMap_eq_toL1 θ, ← M.densityMap_eq_toL1 κ]

/-- Both signs of t and every direction, including h=0, use the actual event-based probability TV. -/
theorem probabilityTV_directional_ratio (θ : U) (h : E p) :
    Tendsto (fun t : ℝ =>
      (probabilityTV (μ.withDensity fun x => M.density (localParameterLine θ h t).val x)
        (μ.withDensity fun x => M.density θ.val x)).toReal / |t|)
      (𝓝[≠] (0 : ℝ))
      (𝓝 ((∫ x, ‖⟪(M.score θ).toFun x, h⟫‖ ∂μ.withDensity (fun x => M.density θ.val x)) / 2)) := by
  have he := (M.densityMap_directional_ratio θ h).div_const 2
  apply he.congr'
  filter_upwards [(localParameterLine_eventually_eq M.open_domain θ h).filter_mono nhdsWithin_le_nhds] with t ht
  rw [M.probabilityTV_eq_densityMap_norm, ht]
  ring
end C1DensityScoreModel
end FormalDP
end

end
