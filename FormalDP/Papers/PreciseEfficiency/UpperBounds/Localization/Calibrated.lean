import FormalDP.Papers.PreciseEfficiency.UpperBounds.Localization.Charts
import FormalDP.PrivateStatistics.Mechanisms.BoundedRelease

/-!
# Preliminary localization with exact diameter calibration

Manuscript `lem:private-localization` and `eq:private-localization-estimator`.
A fixed measurable statistic may have any finite global diameter, including zero.
-/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace FormalDP

/-- A zero-diameter identifier can identify at most one parameter, since all
its expectations under probability laws are identical. -/
theorem identifier_subsingleton_of_zero_diameter
    {X : Type*} [MeasurableSpace X] {p d : ℕ}
    (P : E p → Measure X) {K : Set (E p)}
    (hP : ∀ θ ∈ K, IsProbabilityMeasure (P θ)) (f : X → E d)
    (hd : DiameterLE f 0) (hi : InjOn (fun θ => ∫ x, f x ∂P θ) K) :
    K.Subsingleton := by
  intro θ hθ η hη
  letI := hP θ hθ
  letI := hP η hη
  let x₀ : X := Classical.choice (nonempty_of_isProbabilityMeasure (P θ))
  have havg (ν : Measure X) [IsProbabilityMeasure ν] : (∫ x, f x ∂ν) = f x₀ := by
    calc
      _ = ∫ _, f x₀ ∂ν := integral_congr_ae
        (Eventually.of_forall fun x => eq_of_diameterLE_zero f hd x x₀)
      _ = f x₀ := by simp
  exact hi hθ hη ((havg (P θ)).trans (havg (P η)).symm)

/-- Any K-valued readout localizes perfectly when K has only one point. -/
theorem singleton_localization_error_zero
    {X : Type*} [MeasurableSpace X] {p d n : ℕ}
    (M : Mechanism X (E d) n) (P : Measure X) [IsProbabilityMeasure P]
    {K : Set (E p)} (hK : K.Subsingleton)
    (F : E d → E p) (hF : Measurable F) (hFK : ∀ y, F y ∈ K)
    {θ : E p} (hθ : θ ∈ K) {r : ℝ} (hr : 0 ≤ r) :
    (iidOutputLaw (M.postprocess F hF) P).real {z | r < dist z θ} = 0 := by
  have he : iidOutputLaw (M.postprocess F hF) P = (iidOutputLaw M P).map F :=
    (Measure.map_comp _ _ hF).symm
  have hs : MeasurableSet {z : E p | r < dist z θ} :=
    measurableSet_lt measurable_const (by fun_prop)
  have hempty : F ⁻¹' {z | r < dist z θ} = ∅ := by
    ext y
    simp only [mem_preimage, mem_ofPred_eq, hK (hFK y) hθ, dist_self, not_lt.mpr hr,
      mem_empty_iff_false]
  rw [he, measureReal_def, Measure.map_apply hF hs, hempty]
  simp

/-- Exact closest-mean localization for any nonnegative finite diameter bound.
The actual variance is D²/(2n²ρ), and the original super-logarithmic resource
conditions yield uniform o(a⁻²) error, including D=0. -/
theorem exists_calibrated_private_localization
    {X : Type*} [MeasurableSpace X] {p d : ℕ}
    (P : E p → Measure X) {K : Set (E p)} (hK : IsCompact K) (hne : K.Nonempty)
    (hP : ∀ θ ∈ K, IsProbabilityMeasure (P θ)) (f : X → E d) (hf : Measurable f)
    {D : ℝ} (hD : 0 ≤ D) (hd : DiameterLE f D)
    (hc : ContinuousOn (fun θ => ∫ x, f x ∂P θ) K)
    (hi : InjOn (fun θ => ∫ x, f x ∂P θ) K) :
    ∃ F : E d → E p, ∃ hF : Measurable F,
      (∀ y, F y ∈ K) ∧
      (∀ y, ∀ θ ∈ K, dist y (∫ x, f x ∂P (F y)) ≤ dist y (∫ x, f x ∂P θ)) ∧
      (∀ (n : ℕ) (ρ : ℝ), 0 < ρ →
        IsZCDP ((boundedGaussianMean f hf D n ρ).postprocess F hF) ρ) ∧
      ∀ (a : ℕ → ℝ) (m : ℕ → ℕ) (ρ : ℕ → ℝ),
        Tendsto a atTop atTop → (∀ n, 0 < ρ n) →
        Tendsto (fun n => (m n : ℝ) / Real.log (a n)) atTop atTop →
        Tendsto (fun n => ((m n : ℝ)^2 * ρ n) / Real.log (a n)) atTop atTop →
        ∀ r : ℝ, 0 < r →
        Tendsto (fun n => (a n)^2 * ⨆ θ : K,
          (iidOutputLaw ((boundedGaussianMean f hf D (m n) (ρ n)).postprocess F hF)
            (P θ.val)).real {z | r < dist z θ.val}) atTop (𝓝 0) := by
  classical
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  letI : Nonempty K := hne.to_subtype
  letI (θ : K) : IsProbabilityMeasure (P θ.val) := hP θ.val θ.property
  obtain ⟨g, hg, hmin⟩ := exists_measurable_closest_mean
    (fun θ : K => ∫ x, f x ∂P θ.val) hc.restrict
  let F : E d → E p := fun y => (g y).val
  have hF : Measurable F := measurable_subtypeVal.comp hg
  have hFK (y) : F y ∈ K := (g y).property
  have hopt (y) (θ) (hθ : θ ∈ K) :
      dist y (∫ x, f x ∂P (F y)) ≤ dist y (∫ x, f x ∂P θ) := hmin y ⟨θ, hθ⟩
  refine ⟨F, hF, hFK, hopt, ?_, ?_⟩
  · intro n ρ hρ
    exact IsZCDP.postprocess _ (boundedGaussianMean_isZCDP f hf hD hd n hρ) F hF
  · intro a m ρ ha hρ hm hb r hr
    rcases eq_or_lt_of_le hD with hzero | hpos
    · have hsub := identifier_subsingleton_of_zero_diameter P hP f (hzero ▸ hd) hi
      have he (n : ℕ) (θ : K) :
          (iidOutputLaw ((boundedGaussianMean f hf D (m n) (ρ n)).postprocess F hF)
            (P θ.val)).real {z | r < dist z θ.val} = 0 :=
        singleton_localization_error_zero _ _ hsub F hF hFK θ.property hr.le
      simpa only [he, ciSup_const, mul_zero] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    · let Φ := statisticOfDiameter f hf hpos hd
      let G : E d → E p := fun y => F (D • y)
      have hG : Measurable G := hF.comp (by fun_prop)
      obtain ⟨δ, hδ, hloc⟩ := compact_identifier_minimizer_localizes hK hc hi hr
      have hmean (θ : K) : (∫ x, Φ.toFun x ∂P θ.val) = D⁻¹ • ∫ x, f x ∂P θ.val :=
        integral_smul _ _
      have hlocal (θ : K) (y : E d)
          (hy : ‖y - ∫ x, Φ.toFun x ∂P θ.val‖ < δ / D) : dist (G y) θ.val < r := by
        apply hloc θ.val θ.property (D • y) (G y) (hFK _) (hopt _)
        rw [dist_eq_norm]
        have he : D • y - (∫ x, f x ∂P θ.val) = D • (y - ∫ x, Φ.toFun x ∂P θ.val) := by
          rw [smul_sub, hmean, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
        rw [he, norm_smul, Real.norm_of_nonneg hpos.le]
        have hh := (lt_div_iff₀ hpos).mp hy
        simpa only [mul_comm] using hh
      have ht := private_preliminary_uniform_rate (fun θ : K => P θ.val)
        (fun θ : K => θ.val) Φ G hG r (δ / D) (div_pos hδ hpos) hlocal a m ρ ha hρ hm hb
      have he (n : ℕ) : ((boundedGaussianMean f hf D (m n) (ρ n)).postprocess F hF).kernel =
          ((gaussianEmpiricalMean Φ (m n) (ρ n)).postprocess G hG).kernel :=
        boundedGaussianMean_postprocess_normalized f hf hpos hd (m n) (hρ n).le F hF
      simpa only [iidOutputLaw, he] using ht

/-- The manuscript estimator with its exact finite global diameter, including zero. -/
theorem exists_exact_diameter_private_localization
    {X : Type*} [MeasurableSpace X] {p d : ℕ}
    (P : E p → Measure X) {K : Set (E p)} (hK : IsCompact K) (hne : K.Nonempty)
    (hP : ∀ θ ∈ K, IsProbabilityMeasure (P θ)) (f : X → E d) (hf : Measurable f)
    (hd : diameter f ≠ ⊤)
    (hc : ContinuousOn (fun θ => ∫ x, f x ∂P θ) K)
    (hi : InjOn (fun θ => ∫ x, f x ∂P θ) K) :
    ∃ F : E d → E p, ∃ hF : Measurable F,
      (∀ y, F y ∈ K) ∧
      (∀ y, ∀ θ ∈ K, dist y (∫ x, f x ∂P (F y)) ≤ dist y (∫ x, f x ∂P θ)) ∧
      (∀ (n : ℕ) (ρ : ℝ), 0 < ρ →
        IsZCDP ((boundedGaussianMean f hf (diameter f).toReal n ρ).postprocess F hF) ρ) ∧
      ∀ (a : ℕ → ℝ) (m : ℕ → ℕ) (ρ : ℕ → ℝ),
        Tendsto a atTop atTop → (∀ n, 0 < ρ n) →
        Tendsto (fun n => (m n : ℝ) / Real.log (a n)) atTop atTop →
        Tendsto (fun n => ((m n : ℝ)^2 * ρ n) / Real.log (a n)) atTop atTop →
        ∀ r : ℝ, 0 < r →
        Tendsto (fun n => (a n)^2 * ⨆ θ : K,
          (iidOutputLaw ((boundedGaussianMean f hf (diameter f).toReal (m n) (ρ n)).postprocess F hF)
            (P θ.val)).real {z | r < dist z θ.val}) atTop (𝓝 0) := by
  apply exists_calibrated_private_localization P hK hne hP f hf ENNReal.toReal_nonneg _ hc hi
  apply (diameter_le_iff f ENNReal.toReal_nonneg).mp
  rw [ENNReal.ofReal_toReal hd]

end FormalDP
end
