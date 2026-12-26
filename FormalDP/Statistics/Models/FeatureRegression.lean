import FormalDP.Statistics.Models.GaussianExperiment

/-!
# Regression at the original design points

The statistician receives the original locations, even when the design
map fails to be injective. For a finite-dimensional regression function
the score factors through these features with no loss of information.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
namespace FeatureRegression
variable {X : Type*} [MeasurableSpace X] {p : ℕ}

def response (y : ℝ) : E 1 := y • EuclideanSpace.basisFun (Fin 1) ℝ 0

theorem response_measurable : Measurable response := by unfold response; fun_prop

theorem response_apply (y : ℝ) : response y 0 = y := by
  simp [response, EuclideanSpace.basisFun_apply]

theorem response_add (x y : ℝ) : response (x + y) = response x + response y :=
  add_smul x y _

def input (P : Measure X) (σ : ℝ) := P.prod (gaussianLocationLaw 0 σ : Measure (E 1))

instance (P : Measure X) [IsProbabilityMeasure P] (σ : ℝ) :
    IsProbabilityMeasure (input P σ) := by unfold input; infer_instance

def observe (f : X → ℝ) (z : X × E 1) : X × E 1 := (z.1, response (f z.1) + z.2)

theorem observe_measurable {f : X → ℝ} (hf : Measurable f) : Measurable (observe f) :=
  measurable_fst.prodMk ((response_measurable.comp (hf.comp measurable_fst)).add measurable_snd)

def law (P : Measure X) (σ : ℝ) (f : X → ℝ) := (input P σ).map (observe f)

variable {σ : ℝ} (hσ : 0 < σ) (P : Measure X) [IsProbabilityMeasure P]
    (v : X → E p) (hv : Measurable v) (hm : MemLp v 2 P)

def model (θ : E p) (x : X) := ⟪v x,θ⟫

include hv in
theorem model_measurable (θ : E p) : Measurable (model v θ) := (continuous_id.inner continuous_const).measurable.comp hv

def design (z : X × E 1) : E p × E 1 := (v z.1,z.2)

include hv in
theorem design_measurable : Measurable (design v) :=
  (hv.comp measurable_fst).prodMk measurable_snd

include hv in
theorem design_input (σ : ℝ) :
    (input P σ).map (design v) = input (P.map v) σ := by
  have he := Measure.map_prod_map P (gaussianLocationLaw (0 : E 1) σ) hv measurable_id
  rw [Measure.map_id] at he
  exact he.symm

include hσ hv in
theorem design_law (θ : E p) : MeasurePreserving (design v)
    (law P σ (model v θ)) (gaussianRegressionLaw (P.map v) σ θ) := by
  letI : IsProbabilityMeasure (P.map v) := (Measure.isProbabilityMeasure_map_iff hv.aemeasurable).mpr inferInstance
  refine ⟨design_measurable v hv,?_⟩
  rw [gaussianRegressionLaw_eq_map hσ, law, Measure.map_map (design_measurable v hv)
    (observe_measurable (model_measurable v hv θ))]
  change _ = (input (P.map v) σ).map (observe (model id θ))
  rw [← design_input P v hv σ, Measure.map_map
    (observe_measurable (model_measurable id measurable_id θ)) (design_measurable v hv)]
  rfl

include hσ hv in
omit [IsProbabilityMeasure P] in
theorem density_law (θ : E p) :
    (P.prod (gaussianLocationReference 1)).withDensity
      (fun z => (gaussianRegressionDensity σ θ (design v z) : ℝ≥0∞)) = law P σ (model v θ) := by
  have hu : Measurable (fun z => (gaussianRegressionDensity σ θ (design v z) : ℝ≥0∞)) :=
    ((gaussianRegressionDensity_measurable σ θ).comp
    (design_measurable v hv)).coe_nnreal_ennreal
  have hf := observe_measurable (model_measurable v hv θ)
  ext s hs
  rw [withDensity_apply _ hs, ← lintegral_indicator hs, lintegral_prod _
    (hu.indicator hs).aemeasurable, law, Measure.map_apply hf hs, input, Measure.prod_apply (hf hs)]
  apply lintegral_congr
  intro x
  have hx := gaussianLocationDensity_law (linearRegressionPredictor (v x) θ) hσ
  refine Eq.trans ?_ (Eq.trans (congrArg (fun m : Measure (E 1) => m (Prod.mk x ⁻¹' s)) hx) ?_)
  · rw [withDensity_apply _ (measurable_prodMk_left hs), ← lintegral_indicator (measurable_prodMk_left hs)]
    rfl
  · rw [← gaussianLocationLaw_shift, Measure.map_apply (by fun_prop) (measurable_prodMk_left hs)]
    rfl


include hm hv in
omit [IsProbabilityMeasure P] in
theorem design_memLp : MemLp id 2 (P.map v) :=
  (memLp_map_measure_iff measurable_id.aestronglyMeasurable hv.aemeasurable).mpr hm

include hv in
theorem density_joint (σ : ℝ) :
    Measurable (fun z : E p × X × E 1 => gaussianRegressionDensity σ z.1 (design v z.2)) := by
  exact (gaussianRegressionDensity_joint p σ).comp
    (f := fun z : E p × X × E 1 => (z.1,design v z.2))
    (measurable_fst.prodMk ((design_measurable v hv).comp measurable_snd))

variable (U : Set (E p))

def experiment : RegularExperiment U (X × E 1) :=
  letI : IsProbabilityMeasure (P.map v) := (Measure.isProbabilityMeasure_map_iff hv.aemeasurable).mpr inferInstance
  let M := RegularExperiment.gaussianRegression hσ (P.map v) (design_memLp P v hv hm) U
  { ref := P.prod (gaussianLocationReference 1)
    law := ⟨fun θ => law P σ (model v θ),
      measurable_of_density (ν := P.prod (gaussianLocationReference 1)) (fun θ => law P σ (model v θ))
        (fun θ z => gaussianRegressionDensity σ θ (design v z))
        (density_joint v hv σ)
        (density_law hσ P v hv)⟩
    markov := ⟨fun θ => (Measure.isProbabilityMeasure_map_iff
      (observe_measurable (model_measurable v hv θ)).aemeasurable).mpr inferInstance⟩
    score θ := ⟨(M.score θ).toFun ∘ design v,
      (M.score θ).memLp.comp_measurePreserving (design_law hσ P v hv θ), by
        have hμ : (law P σ (model v θ)).map (design v) = M.law θ :=
          (design_law hσ P v hv θ).map_eq
        have hs : AEStronglyMeasurable (M.score θ).toFun ((law P σ (model v θ)).map (design v)) := by
          rw [hμ]
          exact (M.score θ).memLp.aestronglyMeasurable
        have hI := integral_map (design_measurable v hv).aemeasurable hs
        rw [hμ, (M.score θ).centered] at hI
        exact hI.symm⟩
    measurable_score := M.measurable_score.comp
      (f := fun z : E p × X × E 1 => (z.1,design v z.2))
      (measurable_fst.prodMk ((design_measurable v hv).comp measurable_snd))
    density := fun θ z => gaussianRegressionDensity σ θ (design v z)
    measurable_density := density_joint v hv σ
    withDensity := density_law hσ P v hv
    deriv := fun θ _ x => gaussianRegressionDensity_deriv hσ θ (design v x) }

theorem fisher (θ : E p) :
    operatorMatrix p (fisherInformation ((experiment hσ P v hv hm U).score θ)) =
      σ⁻¹^2 • designMoment (P.map v) := by
  letI : IsProbabilityMeasure (P.map v) := (Measure.isProbabilityMeasure_map_iff hv.aemeasurable).mpr inferInstance
  let M := RegularExperiment.gaussianRegression hσ (P.map v) (design_memLp P v hv hm) U
  have he := secondMoment_comp_measurePreserving (M.score θ).toFun (M.score θ).memLp
    (design v) (design_law hσ P v hv θ)
  rw [← RegularExperiment.gaussianRegression_fisher hσ (P.map v) (design_memLp P v hv hm) U θ]
  rw [← secondMoment_score, ← secondMoment_score]
  exact congrArg (operatorMatrix p) he

end FeatureRegression
end FormalDP
end
