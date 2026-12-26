import FormalDP.Statistics.Models.GaussianEnvelope
import FormalDP.Statistics.DensityModels.ObservedExperiment
import FormalDP.Statistics.Models.ClippedLocation
import FormalDP.Probability.GaussianSimulation
import FormalDP.Probability.Spherical

/-!
# Scalar Gaussian regression with correlated errors

The marginals of the design and of the additive error can both be
standard Gaussian while the conditional error scale is arbitrarily
small. The model is dominated and smooth for every positive conditional
scale. The ratio observation has an additive location law.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
open Filter Topology
namespace CorrelatedRegression

local notation "Row" => E 1 × E 1
variable {τ δ : ℝ}

def seed := (stdGaussian (E 1)).prod (stdGaussian (E 1))

instance : IsProbabilityMeasure seed := by unfold seed; infer_instance

def noise (τ δ : ℝ) (z : Row) : E 1 := τ • z.1 + δ • z.2

@[fun_prop]
theorem measurable_noise (τ δ : ℝ) : Measurable (noise τ δ) := by unfold noise; fun_prop

open Complex in
theorem noise_law (h : τ^2 + δ^2 = 1) : seed.map (noise τ δ) = stdGaussian (E 1) := by
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_apply,integral_map (by fun_prop) (by fun_prop)]
  simp_rw [noise,inner_add_left,real_inner_smul_left,← real_inner_smul_right,
    ofReal_add,add_mul,exp_add]
  unfold seed
  rw [integral_prod_mul (fun z : E 1 => Complex.exp ((⟪z,τ • t⟫ : ℂ)*I))
    (fun z : E 1 => Complex.exp ((⟪z,δ • t⟫ : ℂ)*I)),← charFun_apply,← charFun_apply,
    charFun_stdGaussian,charFun_stdGaussian,charFun_stdGaussian,← exp_add]
  congr 1
  have he : ‖τ • t‖^2 + ‖δ • t‖^2 = ‖t‖^2 := by
    rw [norm_smul,norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,
      sq_abs,sq_abs,← add_mul,h,one_mul]
  have hc : (‖τ • t‖ : ℂ)^2 + (‖δ • t‖ : ℂ)^2 = (‖t‖ : ℂ)^2 := by exact_mod_cast he
  linear_combination -hc/2

def row (τ δ : ℝ) (θ : E 1) (z : Row) : Row :=
  (z.1,linearRegressionPredictor z.1 θ + noise τ δ z)

@[fun_prop]
theorem measurable_row (τ δ : ℝ) (θ : E 1) : Measurable (row τ δ θ) := by
  unfold row
  simp only [linearRegressionPredictor,ContinuousLinearMap.smulRight_apply,innerSL_apply_apply]
  fun_prop

def law (τ δ : ℝ) (θ : E 1) := seed.map (row τ δ θ)

instance (τ δ : ℝ) (θ : E 1) : IsProbabilityMeasure (law τ δ θ) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

theorem design_law (τ δ : ℝ) (θ : E 1) :
    (law τ δ θ).map Prod.fst = stdGaussian (E 1) := by
  rw [law,Measure.map_map measurable_fst (measurable_row _ _ _)]
  exact measurePreserving_fst.map_eq

/-- The error is defined on the observed sample space. -/
theorem residual_law (h : τ^2 + δ^2 = 1) (θ : E 1) :
    (law τ δ θ).map (fun z => z.2 - linearRegressionPredictor z.1 θ) = stdGaussian (E 1) := by
  have hm : Measurable (fun z : Row => z.2 - linearRegressionPredictor z.1 θ) := by
    simp only [linearRegressionPredictor,ContinuousLinearMap.smulRight_apply,innerSL_apply_apply]
    fun_prop
  rw [law,Measure.map_map hm (measurable_row _ _ _),← noise_law h]
  congr 1
  funext z
  simp [row]

def shift (τ : ℝ) (z : Row) : Row := (z.1,z.2 + τ • z.1)

@[fun_prop]
theorem measurable_shift (τ : ℝ) : Measurable (shift τ) := by unfold shift; fun_prop

theorem shift_left (τ : ℝ) : Function.LeftInverse (shift (-τ)) (shift τ) := by
  intro z
  simp [shift]

theorem law_eq_shift (τ : ℝ) (hδ : 0 < δ) (θ : E 1) :
    law τ δ θ = (gaussianRegressionLaw (stdGaussian (E 1)) δ θ).map (shift τ) := by
  let μ := stdGaussian (E 1)
  have he : μ.prod (gaussianLocationLaw (0 : E 1) δ) =
      seed.map (Prod.map id (fun e => δ • e)) := by
    have hv : gaussianLocationLaw (0 : E 1) δ = μ.map (fun e => δ • e) := by
      have hx := stdGaussian_map_affine (0 : E 1) δ
      simp only [zero_add] at hx
      rw [gaussianLocationLaw_eq_coordinateGaussian]
      exact hx.symm
    rw [hv]
    have h := Measure.map_prod_map μ μ measurable_id
      (show Measurable (fun e : E 1 => δ • e) by fun_prop)
    rw [Measure.map_id] at h
    exact h
  have hm : Measurable (fun z : Row => (z.1, linearRegressionPredictor z.1 θ + z.2)) := by
    simp only [linearRegressionPredictor,ContinuousLinearMap.smulRight_apply,innerSL_apply_apply]
    fun_prop
  rw [law,gaussianRegressionLaw_eq_map hδ,Measure.map_map (measurable_shift τ) hm,
    he,Measure.map_map ((measurable_shift τ).comp hm) (by fun_prop)]
  congr 1
  funext z
  simp [row,shift,noise,add_assoc,add_comm,add_left_comm]

/-- Every positive conditional scale yields a regular experiment on
the actual recorded pair, with information proportional to δ⁻². -/
theorem regular (τ : ℝ) (hδ : 0 < δ) :
    ∃ G : RegularExperiment (Set.univ : Set (E 1)) (E 1 × E 1), G.Enveloped ∧
      (∀ θ, G.law θ = law τ δ θ) ∧ ∀ θ,
      operatorMatrix 1 (fisherInformation (G.score θ)) =
        δ⁻¹^2 • designMoment (stdGaussian (E 1)) := by
  let P := stdGaussian (E 1)
  have hp : MemLp id 2 P := IsGaussian.memLp_two_id
  let F := RegularExperiment.gaussianRegression hδ P hp Set.univ
  have he : F.Enveloped := RegularExperiment.gaussianRegression_enveloped hδ P hp _
  obtain ⟨G,hg,hl,hi⟩ := F.observed_injection he (measurable_shift τ) (measurable_shift _)
    (shift_left τ)
  refine ⟨G,hg,fun θ => (hl θ).trans (law_eq_shift τ hδ θ).symm,fun θ => ?_⟩
  rw [hi]
  exact RegularExperiment.gaussianRegression_fisher hδ P hp _ θ

def ratio (τ : ℝ) (z : Row) : ℝ := z.2 0 / z.1 0 - τ

@[fun_prop]
theorem measurable_ratio (τ : ℝ) : Measurable (ratio τ) := by unfold ratio; fun_prop

def disturbance (δ : ℝ) (z : Row) : ℝ := δ * (z.2 0 / z.1 0)

@[fun_prop]
theorem measurable_disturbance (δ : ℝ) : Measurable (disturbance δ) := by
  unfold disturbance
  fun_prop

def ratioNoise (δ : ℝ) := seed.map (disturbance δ)

instance (δ : ℝ) : IsProbabilityMeasure (ratioNoise δ) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

theorem ratio_law (τ δ : ℝ) (θ : E 1) :
    (law τ δ θ).map (ratio τ) = (ratioNoise δ).map (fun w => θ 0 + w) := by
  rw [law,ratioNoise,Measure.map_map (measurable_ratio τ) (measurable_row _ _ _),
    Measure.map_map (by fun_prop) (measurable_disturbance _)]
  apply Measure.map_congr
  have hn : ∀ᵐ z ∂stdGaussian (E 1), z ≠ 0 := by
    rw [ae_iff]
    simpa using stdGaussian_zero_singleton (p := 1) (by decide)
  have hz : ∀ᵐ z ∂seed, z.1 ≠ 0 := measurePreserving_fst.quasiMeasurePreserving.ae hn
  filter_upwards [hz] with z h
  have hu : z.1 0 ≠ 0 := by
    intro he
    apply h
    ext j
    fin_cases j
    exact he
  simp only [Function.comp_apply,ratio,row,disturbance,PiLp.add_apply,linearRegressionPredictor_apply,
    PiLp.inner_apply,Fin.sum_univ_one,RCLike.inner_apply,conj_trivial,noise,PiLp.smul_apply,smul_eq_mul]
  field_simp
  ring

open ClippedLocation

theorem clipped_ratio (τ δ : ℝ) (θ : E 1) (hθ : |θ 0| ≤ 2) :
    MeanVariance (law τ δ θ) (fun z => clip 2 (ratio τ z))
      (moment (ratioNoise δ) 2 (θ 0)) (truncated (ratioNoise δ) 2) := by
  have hh : MeanVariance ((ratioNoise δ).map (fun w => θ 0 + w)) (clip 2)
      (moment (ratioNoise δ) 2 (θ 0)) (truncated (ratioNoise δ) 2) :=
    MeanVariance.map (truncated_variance _ hθ) (by fun_prop) (by fun_prop)
  exact hh.comp ⟨measurable_ratio τ,ratio_law τ δ θ⟩

theorem truncated_zero : truncated (ratioNoise 0) 2 = 0 := by
  unfold truncated ratioNoise
  rw [integral_map (measurable_disturbance _).aemeasurable (by fun_prop)]
  simp [disturbance]

/-- Small conditional noise gives arbitrarily small variance in the
bounded statistic. No untruncated Cauchy moment enters this limit. -/
theorem truncated_limit :
    Tendsto (fun δ => truncated (ratioNoise δ) 2) (𝓝 0) (𝓝 0) := by
  let g (δ : ℝ) (z : Row) := min ((disturbance δ z)^2) (16:ℝ)
  have he (δ) : truncated (ratioNoise δ) 2 = ∫ z, g δ z ∂seed := by
    unfold truncated ratioNoise g
    rw [integral_map (measurable_disturbance _).aemeasurable (by fun_prop)]
    norm_num
  have hz : (∫ z, g 0 z ∂seed) = 0 := (he 0).symm.trans truncated_zero
  have hc : ∀ᵐ z ∂seed, Tendsto (fun δ => g δ z) (𝓝 0) (𝓝 (g 0 z)) :=
    ae_of_all _ fun z => (show Continuous (fun δ => g δ z) by unfold g disturbance; fun_prop).tendsto 0
  have hb (δ) : ∀ᵐ z ∂seed, ‖g δ z‖ ≤ 16 := by
    filter_upwards [] with z
    unfold g
    rw [Real.norm_of_nonneg (le_min (sq_nonneg _) (by norm_num))]
    exact min_le_right _ _
  have ht := tendsto_integral_filter_of_dominated_convergence (fun _ => (16:ℝ))
    (F := g) (μ := seed) (Eventually.of_forall fun δ => by unfold g; fun_prop)
    (Eventually.of_forall hb) (integrable_const _) hc
  rw [hz] at ht
  simp_rw [he]
  exact ht

theorem exists_regular_small {v : ℝ} (hv : 0 < v) :
    ∃ τ δ : ℝ, 0 < δ ∧ τ^2 + δ^2 = 1 ∧ truncated (ratioNoise δ) 2 ≤ v := by
  have he : ∀ᶠ δ : ℝ in 𝓝[>] 0, truncated (ratioNoise δ) 2 < v ∧ 0 < δ ∧ δ < 1 := by
    filter_upwards [(truncated_limit.eventually (gt_mem_nhds hv)).filter_mono
      nhdsWithin_le_nhds,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with δ hh hl hu
    exact ⟨hh,hl,hu⟩
  obtain ⟨δ,hh,hp,hu⟩ := he.exists
  exact ⟨Real.sqrt (1-δ^2),δ,hp,by rw [Real.sq_sqrt (by nlinarith)]; ring,le_of_lt hh⟩

end CorrelatedRegression
end FormalDP
end
