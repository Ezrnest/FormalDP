import FormalDP.Statistics.Models.RandomCurve
import FormalDP.Papers.FederatedVanTrees.Regression.Resolution

/-!
# Two experiments generating a noisy curve record

One experiment reveals the perturbed coefficient vector. The other
reveals noisy measurements of the mean and an independent vector of
perturbations. Both reproduce the same law with one latent draw per
curve. The choice can be made separately at each site.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
open CosinePrior FedRate Resolution TrigonometricSystem

open RandomCurve

namespace CurveExperiments
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {p k : ℕ}
    (V : OrthonormalFeatures μ p) {a b c : ℝ} (ha : 0 < a) (U : Set (E p))

variable {Y W : Type} [MeasurableSpace Y] [MeasurableSpace W]

def viaLocation (ha : 0 < a) (U : Set (E p)) (R : Measure W) [IsProbabilityMeasure R]
    (ν : E p → Measure Y) (f : E p × W → Y) (hf : Measurable f)
    (he : ∀ θ, ((prior p a).prod R).map (fun z => f (θ + z.1, z.2)) = ν θ)
    (hb : information a ≤ b) : Lift U ν b :=
  letI := probability p ha
  { Z := E p × W
    experiment := (CosineLocation.experiment ha U).withSeed R
    read := f
    measurable := hf
    law θ _ := by
      change ((CosineLocation.law a θ).prod R).map f = _
      have hm : Measurable (fun x : E p => θ + x) := measurable_const.add measurable_id
      have h := Measure.map_prod_map (prior p a) R hm measurable_id
      rw [Measure.map_id] at h
      rw [CosineLocation.law, h, Measure.map_map hf (hm.prodMap measurable_id)]
      exact he θ
    bound θ _ := by
      rw [RegularExperiment.withSeed_fisher, CosineLocation.fisher]
      exact smul_le_smul_of_nonneg_right hb zero_le_one }

def publicLocation (t : Fin k → X) (hb : information a ≤ b) :
    Lift U (fun θ => (perturbed V ha θ).common t) b :=
  viaLocation ha U (noise k) _ ((perturbed V ha 0).gridRead t)
    ((perturbed V ha 0).gridRead_measurable t) (fun θ => by
      unfold common
      change ((prior p a).prod (noise k)).map _ = ((prior p a).prod (noise k)).map _
      congr 1
      funext z i
      change FeatureRegression.response ((V.regression (0 + (θ + z.1))).eval (t i)) + z.2 i = _
      rw [zero_add]
      rfl) hb

variable (Q : Measure X) [IsProbabilityMeasure Q]

def privateLocation (k : ℕ) (hb : information a ≤ b) :
    Lift U (fun θ => (perturbed V ha θ).independent Q k) b :=
  viaLocation ha U (iidLaw (FeatureRegression.input Q 1) k) _ ((perturbed V ha 0).privateRead k)
    ((perturbed V ha 0).privateRead_measurable k) (fun θ => by
      unfold independent
      change ((prior p a).prod (iidLaw (FeatureRegression.input Q 1) k)).map _ =
        ((prior p a).prod (iidLaw (FeatureRegression.input Q 1) k)).map _
      congr 1
      funext z i
      change FeatureRegression.observe (V.regression (0 + (θ + z.1))).eval (z.2 i) = _
      rw [zero_add]
      rfl) hb

def addShift (k : ℕ) (z : Dataset (X × E 1) k × E p) : Dataset (X × E 1) k :=
  fun i => FeatureRegression.observe (V.regression z.2).eval (z.1 i)

theorem addShift_measurable (k : ℕ) : Measurable (addShift V k) := by
  refine measurable_pi_lambda _ fun i => ?_
  have hi : Measurable (fun z : Dataset (X × E 1) k × E p => z.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  exact hi.fst.prodMk ((FeatureRegression.response_measurable.comp
    ((continuous_fst.inner continuous_snd).measurable.comp
      ((V.measurable.comp hi.fst).prodMk measurable_snd))).add hi.snd)

theorem addShift_law (k : ℕ) (θ : E p) :
    ((iidLaw (FeatureRegression.law Q 1 (V.regression θ).eval) k).prod (prior p a)).map
      (addShift V k) = (perturbed V ha θ).independent Q k := by
  letI := probability p ha
  let R := FeatureRegression.input Q 1
  let f := FeatureRegression.observe (V.regression θ).eval
  have hf := FeatureRegression.observe_measurable (V.regression θ).measurable
  have hg : Measurable (fun z : Dataset (X × E 1) k => fun i => f (z i)) :=
    measurable_pi_lambda _ fun i => hf.comp (measurable_pi_apply i)
  have he := Measure.map_prod_map (iidLaw R k) (prior p a) hg measurable_id
  rw [Measure.map_id, iidLaw_map R k f hf] at he
  change ((iidLaw (R.map f) k).prod (prior p a)).map _ =
    ((prior p a).prod (iidLaw R k)).map ((perturbed V ha θ).privateRead k)
  rw [he, ← Measure.prod_swap (μ := prior p a) (ν := iidLaw R k),
    Measure.map_map (addShift_measurable V k) (hg.prodMap measurable_id),
    Measure.map_map ((addShift_measurable V k).comp (hg.prodMap measurable_id)) measurable_swap]
  congr 1
  funext z i
  change FeatureRegression.observe (V.regression z.1).eval
    (FeatureRegression.observe (V.regression θ).eval (z.2 i)) =
    FeatureRegression.observe (V.regression (θ + z.1)).eval (z.2 i)
  simp only [FeatureRegression.observe, OrthonormalFeatures.regression,
    FeatureRegression.model, inner_add_right, FeatureRegression.response_add]
  congr 1
  abel

variable (hc : 0 ≤ c) (hQ : Q ≤ ENNReal.ofReal c • μ)

def measurements (k : ℕ) (hb : k * c ≤ b) :
    Lift U (fun θ => (perturbed V ha θ).independent Q k) b :=
  letI := probability p ha
  let G := FeatureRegression.experiment zero_lt_one Q V.v V.measurable (V.design_memLp hQ) U
  let F : Fin k → RegularExperiment U (X × E 1) := fun _ => G
  { Z := Dataset (X × E 1) k × E p
    experiment := (RegularExperiment.independent F).withSeed (prior p a)
    read := addShift V k
    measurable := addShift_measurable V k
    law θ _ := addShift_law V ha Q k θ
    bound θ _ := by
      rw [RegularExperiment.withSeed_fisher, RegularExperiment.independent_fisher, map_sum]
      have h : operatorMatrix p (fisherInformation (G.score θ)) ≤
          c • (1 : Matrix (Fin p) (Fin p) ℝ) := by
        unfold G
        rw [FeatureRegression.fisher, inv_one, one_pow, one_smul]
        exact V.design_bound hQ hc
      refine le_trans ?_ (smul_le_smul_of_nonneg_right hb zero_le_one)
      rw [mul_smul, Nat.cast_smul_eq_nsmul]
      simpa only [F, Finset.sum_const, Finset.card_univ, Fintype.card_fin] using
        Finset.sum_le_sum (s := Finset.univ) fun _ : Fin k => fun _ => h }

/-- No lower design bound is required. The smaller of the two information
bounds is realized by a lift of the very same curve distribution. -/
def independentLift (k : ℕ) (hb : min (k * c) (information a) ≤ b) :
    Lift U (fun θ => (perturbed V ha θ).independent Q k) b :=
  if h : k * c ≤ b then measurements V ha U Q hc hQ k h
  else privateLocation V ha U Q k ((min_le_iff.mp hb).resolve_left h)

end CurveExperiments
end FormalDP
end
