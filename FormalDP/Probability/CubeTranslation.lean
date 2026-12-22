import FormalDP.Probability.IntervalTranslation
import FormalDP.Probability.WeakConvergence
import FormalDP.LinearAlgebra.Euclidean

/-!
# Probability / CubeTranslation

The product of centered uniform interval laws is the concrete finite-dimensional
Følner family used for translation averages.  The product-space statements are
kept separate from any choice of coordinates on a finite-dimensional normed
space; a continuous linear equivalence transports the law without changing the
total-variation estimates.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology Interval

namespace FormalDP

/-- The centered product cube law on `Fin d → ℝ`, with half-side length `T`. -/
def cubeLocationLaw (T : ℝ) (d : ℕ) : ProbabilityMeasure (Fin d → ℝ) :=
  ⟨Measure.pi (fun _ : Fin d => uniformLocationLaw 0 (2 * T)), by infer_instance⟩

/-- The cube law whose `i`th coordinate has been translated by `h i`. -/
def cubeLocationLawShift (T : ℝ) (d : ℕ) (h : Fin d → ℝ) :
    ProbabilityMeasure (Fin d → ℝ) :=
  ⟨Measure.pi (fun i : Fin d => uniformLocationLaw (h i) (2 * T)), by infer_instance⟩

@[simp] theorem cubeLocationLaw_coe (T : ℝ) (d : ℕ) :
    (cubeLocationLaw T d : Measure (Fin d → ℝ)) =
      Measure.pi (fun _ : Fin d => uniformLocationLaw 0 (2 * T)) := rfl

@[simp] theorem cubeLocationLawShift_coe (T : ℝ) (d : ℕ) (h : Fin d → ℝ) :
    (cubeLocationLawShift T d h : Measure (Fin d → ℝ)) =
      Measure.pi (fun i : Fin d => uniformLocationLaw (h i) (2 * T)) := rfl

/-- Coordinatewise translation takes the centered product cube to the shifted
product cube. -/
theorem cubeLocationLaw_map_add (T : ℝ) (d : ℕ) (h : Fin d → ℝ) :
    (cubeLocationLaw T d : Measure (Fin d → ℝ)).map (fun x i => x i + h i) =
      (cubeLocationLawShift T d h : Measure (Fin d → ℝ)) := by
  rw [cubeLocationLaw_coe, cubeLocationLawShift_coe]
  have hp := Measure.pi_map_pi
    (μ := fun _ : Fin d => uniformLocationLaw 0 (2 * T))
    (f := fun (i : Fin d) (x : ℝ) => x + h i)
    (fun i => (measurable_id.add measurable_const).aemeasurable)
  rw [hp]
  simp only [uniformLocationLaw_shift_map_add]

private theorem probabilityTV_pi_fin_le_sum
    (n : ℕ) (P Q : Fin n → Measure ℝ)
    [hP : ∀ i, IsProbabilityMeasure (P i)]
    [hQ : ∀ i, IsProbabilityMeasure (Q i)] :
    probabilityTV (Measure.pi P) (Measure.pi Q) ≤
      ∑ i : Fin n, probabilityTV (P i) (Q i) := by
  induction n with
  | zero =>
      have hPQ : Measure.pi P = Measure.pi Q := by
        rw [Measure.pi_of_empty P, Measure.pi_of_empty Q]
      calc
        probabilityTV (Measure.pi P) (Measure.pi Q) =
            probabilityTV (Measure.pi P) (Measure.pi P) := by
          simpa only [hPQ]
        _ = 0 := probabilityTV_self _
        _ ≤ ∑ i : Fin 0, probabilityTV (P i) (Q i) := by simp
  | succ n ih =>
      have hrest := ih
        (P := fun j : Fin n => P ((0 : Fin (n + 1)).succAbove j))
        (Q := fun j : Fin n => Q ((0 : Fin (n + 1)).succAbove j))
      have hprod :
          probabilityTV
              ((P 0).prod (Measure.pi
                (fun j : Fin n => P ((0 : Fin (n + 1)).succAbove j))))
              ((Q 0).prod (Measure.pi
                (fun j : Fin n => Q ((0 : Fin (n + 1)).succAbove j)))) =
            probabilityTV (Measure.pi P) (Measure.pi Q) := by
        apply probabilityTV_measurePreserving_equiv_eq
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0)
        · exact measurePreserving_piFinSuccAbove P 0
        · exact measurePreserving_piFinSuccAbove Q 0
      calc
        probabilityTV (Measure.pi P) (Measure.pi Q) =
            probabilityTV
              ((P 0).prod (Measure.pi
                (fun j : Fin n => P ((0 : Fin (n + 1)).succAbove j))))
              ((Q 0).prod (Measure.pi
                (fun j : Fin n => Q ((0 : Fin (n + 1)).succAbove j)))) :=
          hprod.symm
        _ ≤ probabilityTV (P 0) (Q 0) +
              probabilityTV (Measure.pi
                (fun j : Fin n => P ((0 : Fin (n + 1)).succAbove j)))
                (Measure.pi
                  (fun j : Fin n => Q ((0 : Fin (n + 1)).succAbove j))) :=
          probabilityTV_prod_telescope_le _ _ _ _
        _ ≤ probabilityTV (P 0) (Q 0) +
              ∑ j : Fin n,
                probabilityTV (P ((0 : Fin (n + 1)).succAbove j))
                  (Q ((0 : Fin (n + 1)).succAbove j)) := by
          simpa [add_comm] using
            (add_le_add_left hrest (probabilityTV (P 0) (Q 0)))
        _ = ∑ i : Fin (n + 1), probabilityTV (P i) (Q i) := by
          rw [Fin.sum_univ_succAbove _ (0 : Fin (n + 1))]

/-- The cube's translation TV is bounded by the sum of the coordinate TV
distances. -/
theorem cubeLocationLaw_probabilityTV_shift_le
    (T : ℝ) (d : ℕ) (h : Fin d → ℝ) (hT : 0 < T) :
    probabilityTV (cubeLocationLaw T d : Measure (Fin d → ℝ))
        (cubeLocationLawShift T d h : Measure (Fin d → ℝ)) ≤
      ∑ i : Fin d, ENNReal.ofReal (min 1 (|h i| / (2 * T))) := by
  change probabilityTV
      (Measure.pi (fun _ : Fin d => uniformLocationLaw 0 (2 * T)))
      (Measure.pi (fun i : Fin d => uniformLocationLaw (h i) (2 * T))) ≤
    ∑ i : Fin d, ENNReal.ofReal (min 1 (|h i| / (2 * T)))
  calc
    probabilityTV
        (Measure.pi (fun _ : Fin d => uniformLocationLaw 0 (2 * T)))
        (Measure.pi (fun i : Fin d => uniformLocationLaw (h i) (2 * T))) ≤
        ∑ i : Fin d,
          probabilityTV (uniformLocationLaw 0 (2 * T))
            (uniformLocationLaw (h i) (2 * T)) :=
      probabilityTV_pi_fin_le_sum _ _ _
    _ ≤ ∑ i : Fin d, ENNReal.ofReal (min 1 (|h i| / (2 * T))) := by
      exact Finset.sum_le_sum (fun i _ =>
        uniformLocationLaw_probabilityTV_shift_le_min T (h i) hT)

/-- Every fixed translation becomes negligible for the product cube as its
side length tends to infinity.  The zero-dimensional case is included: both
the product and the coordinate sum are then the unique empty product law. -/
theorem cubeLocationLaw_probabilityTV_shift_tendsto_zero
    (d : ℕ) (h : Fin d → ℝ) :
    Tendsto
      (fun T : ℝ =>
        probabilityTV (cubeLocationLaw T d : Measure (Fin d → ℝ))
          (cubeLocationLawShift T d h : Measure (Fin d → ℝ)))
      atTop (𝓝 0) := by
  have hsum : Tendsto
      (fun T : ℝ =>
        ∑ i : Fin d,
          probabilityTV (uniformLocationLaw 0 (2 * T))
            (uniformLocationLaw (h i) (2 * T)))
      atTop (𝓝 0) := by
    have hi : ∀ i : Fin d,
        Tendsto
          (fun T : ℝ =>
            probabilityTV (uniformLocationLaw 0 (2 * T))
              (uniformLocationLaw (h i) (2 * T)))
          atTop (𝓝 0) := fun i =>
      uniformLocationLaw_probabilityTV_shift_tendsto_zero (h i)
    simpa using
      (tendsto_finsetSum (s := (Finset.univ : Finset (Fin d)))
        (fun i _ => hi i))
  have hbound : ∀ᶠ T : ℝ in atTop,
      probabilityTV (cubeLocationLaw T d : Measure (Fin d → ℝ))
          (cubeLocationLawShift T d h : Measure (Fin d → ℝ)) ≤
        ∑ i : Fin d,
          probabilityTV (uniformLocationLaw 0 (2 * T))
            (uniformLocationLaw (h i) (2 * T)) := by
    filter_upwards [] with T
    change probabilityTV
        (Measure.pi (fun _ : Fin d => uniformLocationLaw 0 (2 * T)))
        (Measure.pi (fun i : Fin d => uniformLocationLaw (h i) (2 * T))) ≤ _
    exact probabilityTV_pi_fin_le_sum _ _ _
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hsum
    (Filter.Eventually.of_forall (fun _ => bot_le)) hbound

section Transport

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Transport the product cube law through a continuous linear equivalence into
an arbitrary finite-dimensional coordinate space. -/
def cubeLocationLawMap (T : ℝ) (e : (Fin d → ℝ) ≃L[ℝ] E) :
    ProbabilityMeasure E :=
  ⟨Measure.map e (cubeLocationLaw T d : Measure (Fin d → ℝ)),
    Measure.isProbabilityMeasure_map e.continuous.measurable.aemeasurable⟩

/-- The transported cube law after translating by `v` in the target space. -/
def cubeLocationLawMapShift (T : ℝ) (e : (Fin d → ℝ) ≃L[ℝ] E) (v : E) :
    ProbabilityMeasure E :=
  ⟨Measure.map e
      (cubeLocationLawShift T d (e.symm v) : Measure (Fin d → ℝ)),
    Measure.isProbabilityMeasure_map e.continuous.measurable.aemeasurable⟩

@[simp] theorem cubeLocationLawMap_coe (T : ℝ) (e : (Fin d → ℝ) ≃L[ℝ] E) :
    (cubeLocationLawMap T e : Measure E) =
      Measure.map e (cubeLocationLaw T d : Measure (Fin d → ℝ)) := rfl

@[simp] theorem cubeLocationLawMapShift_coe
    (T : ℝ) (e : (Fin d → ℝ) ≃L[ℝ] E) (v : E) :
    (cubeLocationLawMapShift T e v : Measure E) =
      Measure.map e
        (cubeLocationLawShift T d (e.symm v) : Measure (Fin d → ℝ)) := rfl

/-- In the transported coordinates, target translation is exactly the
coordinatewise shift of the cube. -/
theorem cubeLocationLawMap_map_add
    (T : ℝ) (e : (Fin d → ℝ) ≃L[ℝ] E) (v : E) :
    (cubeLocationLawMap T e : Measure E).map (fun x => x + v) =
      (cubeLocationLawMapShift T e v : Measure E) := by
  change (Measure.map (fun x : E => x + v)
      (Measure.map e (cubeLocationLaw T d : Measure (Fin d → ℝ)))) =
    Measure.map e
      (cubeLocationLawShift T d (e.symm v) : Measure (Fin d → ℝ))
  rw [Measure.map_map (by fun_prop) e.continuous.measurable]
  have hcomp : (fun x : Fin d → ℝ => e x + v) =
      (fun x : Fin d → ℝ => e (x + e.symm v)) := by
    funext x
    simp
  change Measure.map (fun x : Fin d → ℝ => e x + v)
      (cubeLocationLaw T d : Measure (Fin d → ℝ)) = _
  rw [hcomp]
  have hmap : Measure.map (fun x : Fin d → ℝ => e (x + e.symm v))
      (cubeLocationLaw T d : Measure (Fin d → ℝ)) =
      Measure.map e
        ((Measure.map (fun x : Fin d → ℝ => x + e.symm v)
          (cubeLocationLaw T d : Measure (Fin d → ℝ)))) := by
    simpa [Function.comp_def] using
      (Measure.map_map e.continuous.measurable (by fun_prop)
        (μ := (cubeLocationLaw T d : Measure (Fin d → ℝ)))
        (f := fun x : Fin d → ℝ => x + e.symm v) (g := e)).symm
  rw [hmap]
  exact congrArg (Measure.map e) (cubeLocationLaw_map_add T d (e.symm v))

/-- A continuous linear transport cannot increase the cube's translation TV. -/
theorem cubeLocationLawMap_probabilityTV_shift_le
    (T : ℝ) (e : (Fin d → ℝ) ≃L[ℝ] E) (v : E) (hT : 0 < T) :
    probabilityTV (cubeLocationLawMap T e : Measure E)
        (cubeLocationLawMapShift T e v : Measure E) ≤
      ∑ i : Fin d,
        ENNReal.ofReal (min 1 (|e.symm v i| / (2 * T))) := by
  letI : IsProbabilityMeasure
      (Measure.map e (cubeLocationLaw T d : Measure (Fin d → ℝ))) :=
    Measure.isProbabilityMeasure_map e.continuous.measurable.aemeasurable
  letI : IsProbabilityMeasure
      (Measure.map e
        (cubeLocationLawShift T d (e.symm v) : Measure (Fin d → ℝ))) :=
    Measure.isProbabilityMeasure_map e.continuous.measurable.aemeasurable
  change probabilityTV
      (Measure.map e (cubeLocationLaw T d : Measure (Fin d → ℝ)))
      (Measure.map e
        (cubeLocationLawShift T d (e.symm v) : Measure (Fin d → ℝ))) ≤ _
  calc
    _ ≤ probabilityTV (cubeLocationLaw T d : Measure (Fin d → ℝ))
        (cubeLocationLawShift T d (e.symm v) : Measure (Fin d → ℝ)) :=
      probabilityTV_map_le _ _ e e.continuous.measurable
    _ ≤ _ := cubeLocationLaw_probabilityTV_shift_le T d (e.symm v) hT

/-- The transported cube law is Følner for every fixed target translation. -/
theorem cubeLocationLawMap_probabilityTV_shift_tendsto_zero
    (e : (Fin d → ℝ) ≃L[ℝ] E) (v : E) :
    Tendsto
      (fun T : ℝ =>
        probabilityTV (cubeLocationLawMap T e : Measure E)
          (cubeLocationLawMapShift T e v : Measure E))
      atTop (𝓝 0) := by
  have hsum : Tendsto
      (fun T : ℝ =>
        ∑ i : Fin d,
          probabilityTV (uniformLocationLaw 0 (2 * T))
            (uniformLocationLaw ((e.symm v) i) (2 * T)))
      atTop (𝓝 0) := by
    have hi : ∀ i : Fin d,
        Tendsto
          (fun T : ℝ =>
            probabilityTV (uniformLocationLaw 0 (2 * T))
              (uniformLocationLaw ((e.symm v) i) (2 * T)))
          atTop (𝓝 0) := fun i =>
      uniformLocationLaw_probabilityTV_shift_tendsto_zero ((e.symm v) i)
    simpa using
      (tendsto_finsetSum (s := (Finset.univ : Finset (Fin d)))
        (fun i _ => hi i))
  have hbound : ∀ᶠ T : ℝ in atTop,
      probabilityTV (cubeLocationLawMap T e : Measure E)
          (cubeLocationLawMapShift T e v : Measure E) ≤
        ∑ i : Fin d,
          probabilityTV (uniformLocationLaw 0 (2 * T))
            (uniformLocationLaw ((e.symm v) i) (2 * T)) := by
    filter_upwards [] with T
    letI : IsProbabilityMeasure
        (Measure.map e (cubeLocationLaw T d : Measure (Fin d → ℝ))) :=
      Measure.isProbabilityMeasure_map e.continuous.measurable.aemeasurable
    letI : IsProbabilityMeasure
        (Measure.map e
          (cubeLocationLawShift T d (e.symm v) : Measure (Fin d → ℝ))) :=
      Measure.isProbabilityMeasure_map e.continuous.measurable.aemeasurable
    have hmap := probabilityTV_map_le
      (cubeLocationLaw T d : Measure (Fin d → ℝ))
      (cubeLocationLawShift T d (e.symm v) : Measure (Fin d → ℝ))
      e e.continuous.measurable
    change probabilityTV
        (Measure.map e (cubeLocationLaw T d : Measure (Fin d → ℝ)))
        (Measure.map e
          (cubeLocationLawShift T d (e.symm v) : Measure (Fin d → ℝ))) ≤ _
    exact hmap.trans (probabilityTV_pi_fin_le_sum _ _ _)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hsum
    (Filter.Eventually.of_forall (fun _ => bot_le)) hbound

end Transport

section Euclidean

/-- The canonical continuous linear equivalence from coordinate vectors to the
project's Euclidean space `E d`. -/
def cubeCoordinateEquiv (d : ℕ) : (Fin d → ℝ) ≃L[ℝ] E d :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm

/-- The product cube law on `E d`. -/
def cubeLocationLawEuclidean (T : ℝ) (d : ℕ) : ProbabilityMeasure (E d) :=
  cubeLocationLawMap T (cubeCoordinateEquiv d)

/-- The translated product cube law on `E d`. -/
def cubeLocationLawEuclideanShift (T : ℝ) (d : ℕ) (v : E d) :
    ProbabilityMeasure (E d) :=
  cubeLocationLawMapShift T (cubeCoordinateEquiv d) v

theorem cubeLocationLawEuclidean_probabilityTV_shift_le
    (T : ℝ) (d : ℕ) (v : E d) (hT : 0 < T) :
    probabilityTV (cubeLocationLawEuclidean T d : Measure (E d))
        (cubeLocationLawEuclideanShift T d v : Measure (E d)) ≤
      ∑ i : Fin d,
        ENNReal.ofReal
          (min 1 (|(cubeCoordinateEquiv d).symm v i| / (2 * T))) :=
  cubeLocationLawMap_probabilityTV_shift_le T (cubeCoordinateEquiv d) v hT

theorem cubeLocationLawEuclidean_probabilityTV_shift_tendsto_zero
    (d : ℕ) (v : E d) :
    Tendsto
      (fun T : ℝ =>
        probabilityTV (cubeLocationLawEuclidean T d : Measure (E d))
          (cubeLocationLawEuclideanShift T d v : Measure (E d)))
      atTop (𝓝 0) :=
  cubeLocationLawMap_probabilityTV_shift_tendsto_zero
    (cubeCoordinateEquiv d) v

end Euclidean

end FormalDP
