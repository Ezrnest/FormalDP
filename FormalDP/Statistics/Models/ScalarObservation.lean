import FormalDP.Probability.MeasurableEncoding
import FormalDP.Statistics.Models.RandomCurve

/-!
# Scalar Gaussian observations and whole-curve records

The one-dimensional vector representation used to calculate Fisher
information projects to the real response with its specified Gaussian
noise. Include each location in the record, even on a public grid.
The maps have total measurable decoders on the full input alphabets.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
namespace ScalarObservation
open FeatureRegression
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p k : ℕ}

def one : MeasurableEncoding (E 1) ℝ where
  encode y := y 0
  decode := response
  measurable_encode := by fun_prop
  measurable_decode := response_measurable
  leftInverse y := by
    ext j
    rw [Subsingleton.elim j 0, response_apply]

theorem one_surjective : Function.Surjective one.encode :=
  fun y => ⟨response y,response_apply y⟩

def pair (X : Type*) [MeasurableSpace X] :=
  (MeasurableEncoding.refl X).prod one

def curve (X : Type*) [MeasurableSpace X] (k : ℕ) :=
  MeasurableEncoding.pi (fun _ : Fin k => pair X)

def grid (t : Fin k → X) : MeasurableEncoding (Dataset (E 1) k) (Dataset (X × ℝ) k) where
  encode y j := (t j, one.encode (y j))
  decode z j := one.decode (z j).2
  measurable_encode := Measurable.of_eval fun j =>
    measurable_const.prodMk (one.measurable_encode.comp (measurable_pi_apply j))
  measurable_decode := Measurable.of_eval fun j =>
    one.measurable_decode.comp (measurable_pi_apply j).snd
  leftInverse _ := funext fun _ => one.leftInverse _

/-- All scales, including a zero error, transport to the scalar law. -/
theorem gaussian (θ : E 1) (σ : ℝ) :
    (gaussianLocationLaw θ σ).map one.encode = gaussianReal (θ 0) (NNReal.mk (σ^2) (sq_nonneg σ)) := by
  rw [gaussianLocationLaw_eq_coordinateGaussian,coordinateGaussian,
    Measure.map_map one.measurable_encode (euclideanCoordinateEquiv 1).measurable]
  exact (measurePreserving_eval (fun j => gaussianReal (θ j) (NNReal.mk (σ^2) (sq_nonneg σ))) 0).map_eq

def inputReal (Q : Measure X) (σ : ℝ) :=
  Q.prod (gaussianReal 0 (NNReal.mk (σ^2) (sq_nonneg σ)))

instance (Q : Measure X) [IsProbabilityMeasure Q] (σ : ℝ) :
    IsProbabilityMeasure (inputReal Q σ) := by unfold inputReal; infer_instance

theorem input_map (Q : Measure X) [IsProbabilityMeasure Q] (σ : ℝ) :
    (input Q σ).map (pair X).encode = inputReal Q σ := by
  have he := Measure.map_prod_map Q (gaussianLocationLaw (0 : E 1) σ)
    measurable_id one.measurable_encode
  rw [Measure.map_id,gaussian] at he
  exact he.symm

def read (f : X → ℝ) (z : X × ℝ) := (z.1, f z.1 + z.2)

theorem measurable_read {f : X → ℝ} (hf : Measurable f) : Measurable (read f) :=
  measurable_fst.prodMk ((hf.comp measurable_fst).add measurable_snd)

def regression (Q : Measure X) (σ : ℝ) (f : X → ℝ) := (inputReal Q σ).map (read f)

theorem read_observe (f : X → ℝ) (z : X × E 1) :
    (pair X).encode (observe f z) = read f ((pair X).encode z) := by
  refine Prod.ext rfl ?_
  change (response (f z.1) + z.2) 0 = f z.1 + z.2 0
  rw [PiLp.add_apply,response_apply]

theorem regression_map (Q : Measure X) [IsProbabilityMeasure Q] (σ : ℝ)
    {f : X → ℝ} (hf : Measurable f) :
    (FeatureRegression.law Q σ f).map (pair X).encode = regression Q σ f := by
  rw [FeatureRegression.law,regression,← input_map,
    Measure.map_map (pair X).measurable_encode (observe_measurable hf),
    Measure.map_map (measurable_read hf) (pair X).measurable_encode]
  exact congrArg (Measure.map · (input Q σ)) (funext (read_observe f))

theorem linear_map (Q : Measure (E p)) [IsProbabilityMeasure Q] {σ : ℝ}
    (hσ : 0 < σ) (θ : E p) :
    (gaussianRegressionLaw Q σ θ).map (pair (E p)).encode =
      regression Q σ (fun x => ⟪x,θ⟫) := by
  have he : (fun z : E p × E 1 => (z.1, linearRegressionPredictor z.1 θ + z.2)) =
      observe (fun x : E p => ⟪x,θ⟫) := rfl
  rw [gaussianRegressionLaw_eq_map hσ, he]
  exact regression_map Q σ (f := fun x : E p => ⟪x,θ⟫) (by fun_prop)

variable (P : RandomCurve μ)

def privateRead (k : ℕ) (z : P.Ω × Dataset (X × ℝ) k) : Dataset (X × ℝ) k :=
  fun j => read (P.path z.1).eval (z.2 j)

theorem measurable_privateRead (k : ℕ) : Measurable (privateRead P k) := by
  refine Measurable.of_eval fun j => ?_
  have h : Measurable (fun z : P.Ω × Dataset (X × ℝ) k => z.2 j) :=
    (measurable_pi_apply j).comp measurable_snd
  exact h.fst.prodMk ((P.joint.comp (measurable_fst.prodMk h.fst)).add h.snd)

def independent (Q : Measure X) (k : ℕ) :=
  (P.law.prod (iidLaw (inputReal Q 1) k)).map (privateRead P k)

theorem independent_map (Q : Measure X) [IsProbabilityMeasure Q] (k : ℕ) :
    (P.independent Q k).map (curve X k).encode = independent P Q k := by
  have hx : (iidLaw (input Q 1) k).map (curve X k).encode = iidLaw (inputReal Q 1) k := by
    rw [← input_map]
    exact iidLaw_map _ k _ (pair X).measurable_encode
  have he := Measure.map_prod_map P.law (iidLaw (input Q 1) k)
    measurable_id (curve X k).measurable_encode
  rw [Measure.map_id,hx] at he
  rw [RandomCurve.independent,independent,he,Measure.map_map (curve X k).measurable_encode
    (P.privateRead_measurable k),Measure.map_map (measurable_privateRead P k)
    (measurable_id.prodMap (curve X k).measurable_encode)]
  congr 1
  funext z j
  exact read_observe (P.path z.1).eval (z.2 j)

def publicRead (t : Fin k → X) (z : P.Ω × Dataset ℝ k) : Dataset (X × ℝ) k :=
  fun j => (t j, (P.path z.1).eval (t j) + z.2 j)

theorem measurable_publicRead (t : Fin k → X) : Measurable (publicRead P t) :=
  Measurable.of_eval fun i => measurable_const.prodMk
    ((P.joint.comp (measurable_fst.prodMk measurable_const)).add
      ((measurable_pi_apply i).comp measurable_snd))

def common (t : Fin k → X) :=
  (P.law.prod (iidLaw (gaussianReal 0 1) k)).map (publicRead P t)

theorem common_map (t : Fin k → X) :
    (P.common t).map (grid t).encode = common P t := by
  let e := MeasurableEncoding.pi (fun _ : Fin k => one)
  have hx : (RandomCurve.noise k).map e.encode = iidLaw (gaussianReal 0 1) k := by
    have hu := iidLaw_map (gaussianLocationLaw (0 : E 1) 1) k _ one.measurable_encode
    have hv : NNReal.mk (1^2) (sq_nonneg (1 : ℝ)) = 1 := NNReal.eq (one_pow 2)
    rw [gaussian,hv] at hu
    exact hu
  have he := Measure.map_prod_map P.law (RandomCurve.noise k) measurable_id e.measurable_encode
  rw [Measure.map_id,hx] at he
  rw [RandomCurve.common,common,he,Measure.map_map (grid t).measurable_encode
    (P.gridRead_measurable t),Measure.map_map (measurable_publicRead P t)
    (measurable_id.prodMap e.measurable_encode)]
  congr 1
  funext z j
  refine Prod.ext rfl ?_
  change (response ((P.path z.1).eval (t j)) + z.2 j) 0 =
    (P.path z.1).eval (t j) + z.2 j 0
  rw [PiLp.add_apply,response_apply]

/-- Sample the entire location vector independently of a path and of the
standard Gaussian errors. Each output stores its location and real response. -/
def located (T : Measure (Dataset X k)) :=
  (P.law.prod (T.prod (iidLaw (gaussianReal 0 1) k))).map
    (fun z j => (z.2.1 j, (P.path z.1).eval (z.2.1 j) + z.2.2 j))

private theorem located_measurable :
    Measurable (fun (z : P.Ω × Dataset X k × Dataset ℝ k) j =>
      (z.2.1 j, (P.path z.1).eval (z.2.1 j) + z.2.2 j)) := by
  refine Measurable.of_eval fun j => ?_
  have h := (measurable_pi_apply j).comp
    (measurable_snd.fst : Measurable (fun z : P.Ω × Dataset X k × Dataset ℝ k => z.2.1))
  exact h.prodMk ((P.joint.comp (measurable_fst.prodMk h)).add (by fun_prop))

/-- Equation (31) with independent locations. The path is sampled once per curve,
and the entire error vector is independent of both path and design. -/
theorem independent_model (Q : Measure X) [IsProbabilityMeasure Q] (k : ℕ) :
    independent P Q k = located P (iidLaw Q k) := by
  have hm := (measurePreserving_arrowProdEquivProdArrow X ℝ (Fin k)
    (fun _ => Q) (fun _ => gaussianReal 0 1)).symm
  have hx : ((iidLaw Q k).prod (iidLaw (gaussianReal 0 1) k)).map
      (MeasurableEquiv.arrowProdEquivProdArrow X ℝ (Fin k)).symm = iidLaw (inputReal Q 1) k := by
    have hv : NNReal.mk (1^2) (sq_nonneg (1 : ℝ)) = 1 := NNReal.eq (one_pow 2)
    unfold inputReal
    rw [hv]
    exact hm.map_eq
  have he := Measure.map_prod_map P.law ((iidLaw Q k).prod (iidLaw (gaussianReal 0 1) k))
    measurable_id hm.measurable
  rw [Measure.map_id,hx] at he
  rw [independent,he,Measure.map_map (measurable_privateRead P k)
    (measurable_id.prodMap hm.measurable)]
  rfl

/-- The same measurement law (31) on every deterministic grid, even with repeated points. -/
theorem common_model (t : Fin k → X) :
    common P t = located P (Measure.dirac t) := by
  have he := Measure.map_prod_map P.law (iidLaw (gaussianReal 0 1) k) measurable_id
    (measurable_const.prodMk measurable_id : Measurable (Prod.mk t : Dataset ℝ k → _))
  rw [Measure.map_id,← Measure.dirac_prod] at he
  rw [located,he,Measure.map_map (located_measurable P)
    (measurable_id.prodMap (show Measurable (Prod.mk t : Dataset ℝ k → _) by fun_prop))]
  rfl

theorem located_locations (T : Measure (Dataset X k)) [IsProbabilityMeasure T] :
    (located P T).map (fun z j => (z j).1) = T := by
  unfold located
  rw [Measure.map_map (by fun_prop) (located_measurable P)]
  change (P.law.prod (T.prod (iidLaw (gaussianReal 0 1) k))).map
    (Prod.fst ∘ Prod.snd) = T
  rw [← Measure.map_map measurable_fst measurable_snd, Measure.map_snd_prod, measure_univ,
    one_smul, Measure.map_fst_prod, measure_univ, one_smul]

/-- Equation (32). Recover the iid location law from a private record. -/
theorem independent_locations (Q : Measure X) [IsProbabilityMeasure Q] (k : ℕ) :
    (independent P Q k).map (fun z j => (z j).1) = iidLaw Q k := by
  rw [independent_model, located_locations]

/-- Equation (35). The locations in the common-design record are deterministic. -/
theorem common_locations (t : Fin k → X) :
    (common P t).map (fun z j => (z j).1) = Measure.dirac t := by
  rw [common_model, located_locations]

end ScalarObservation
end FormalDP
end
