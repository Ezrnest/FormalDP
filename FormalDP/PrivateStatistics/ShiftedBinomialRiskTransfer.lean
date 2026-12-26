import FormalDP.PrivateStatistics.ShiftedBinomialProduct
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Transferring finite shifted-binomial risk to the actual report space. -/

noncomputable section
open Set MeasureTheory ProbabilityTheory Classical
open scoped ENNReal

namespace FormalDP

variable {ι : Type*} [Fintype ι] {n L : ι → ℕ}

private def shiftedBinomialFeasibleEmbedding :
    (∀ i, FeasibleShiftedBin (n i) (L i)) ↪ (∀ i, Fin (L i) × ℕ) where
  toFun y i := ((y i).val.1, (y i).val.2.val)
  inj' := by
    intro x y h
    funext i
    have hi := congrFun h i
    apply Subtype.ext
    exact Prod.ext (congrArg (fun z : Fin (L i) × ℕ => z.1) hi)
      (Fin.ext (congrArg (fun z : Fin (L i) × ℕ => z.2) hi))

/-- Extend a feasible-bin estimator to every possible report in a fixed,
parameter-independent way. Reports outside the finite support have mass zero. -/
def shiftedBinomialReportEstimator (f : (∀ i, FeasibleShiftedBin (n i) (L i)) → ℝ) :
    (∀ i, Fin (L i) × ℕ) → ℝ :=
  fun y => if h : ∃ x, shiftedBinomialFeasibleEmbedding (n := n) (L := L) x = y then
    f (Classical.choose h) else 0

theorem shiftedBinomialReportEstimator_measurable (f : (∀ i, FeasibleShiftedBin (n i) (L i)) → ℝ) :
    Measurable (shiftedBinomialReportEstimator f) := measurable_of_countable _

private theorem shiftedBinomialReportEstimator_embed (f : (∀ i, FeasibleShiftedBin (n i) (L i)) → ℝ)
    (x : ∀ i, FeasibleShiftedBin (n i) (L i)) :
    shiftedBinomialReportEstimator f (shiftedBinomialFeasibleEmbedding (n := n) (L := L) x) = f x := by
  unfold shiftedBinomialReportEstimator
  have h : ∃ a, shiftedBinomialFeasibleEmbedding (n := n) (L := L) a = shiftedBinomialFeasibleEmbedding x :=
    ⟨x,rfl⟩
  rw [dite_eq_left h]
  exact congrArg f (shiftedBinomialFeasibleEmbedding.injective (Classical.choose_spec h))

/-- Exact squared risk under the full reported product law agrees with the
finite sum on the common feasible bins. -/
theorem shiftedBinomialProductRisk_integrable_eq_integral (hL : ∀ i, 0 < L i) (p : ι → Icc (0:ℝ) 1)
    (f : (∀ i, FeasibleShiftedBin (n i) (L i)) → ℝ) (θ : ℝ) :
    Integrable (fun y => (shiftedBinomialReportEstimator f y-θ)^2)
      (Measure.pi (fun i => shiftedBinomialLaw (n i) (L i) (hL i) (p i))) ∧
    (∫ y, (shiftedBinomialReportEstimator f y-θ)^2
      ∂(Measure.pi (fun i => shiftedBinomialLaw (n i) (L i) (hL i) (p i)))) =
      ∑ y, shiftedBinomialProductMass (fun i => p i) y * (f y-θ)^2 := by
  let Y := ∀ i, FeasibleShiftedBin (n i) (L i)
  let Z := ∀ i, Fin (L i) × ℕ
  let e : Y ↪ Z := shiftedBinomialFeasibleEmbedding
  let μ : Measure Z := Measure.pi (fun i => shiftedBinomialLaw (n i) (L i) (hL i) (p i))
  haveI : IsProbabilityMeasure μ := Measure.pi.instIsProbabilityMeasure _
  let s : Finset Z := Finset.univ.map e
  let w (y : Y) := shiftedBinomialProductMass (fun i => p i) y
  have hs (y : Y) : μ.real {e y} = w y :=
    (shiftedBinomialProductMass_eq_measureReal hL p y).symm
  have hsum : μ.real (s : Set Z) = 1 := by
    rw [← sum_measureReal_singleton, Finset.sum_map]
    simp_rw [hs]
    exact shiftedBinomialProductMass_total n L hL (fun i => p i)
  have htop : μ (s : Set Z) = 1 := by
    have he : μ (s : Set Z) = ENNReal.ofReal (μ.real (s : Set Z)) := by
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
    rw [he, hsum, ENNReal.ofReal_one]
  have hnull : μ (s : Set Z)ᶜ = 0 := by
    rw [measure_compl s.finite_toSet.measurableSet (measure_ne_top μ _), measure_univ, htop, tsub_self]
  have hrestrict : μ.restrict (s : Set Z) = μ :=
    Measure.restrict_eq_self_of_ae_mem (by exact ae_iff.mpr hnull)
  let g (y : Z) := (shiftedBinomialReportEstimator f y-θ)^2
  have hi : IntegrableOn g (s : Set Z) μ := IntegrableOn.finset
  refine ⟨?_,?_⟩
  · change Integrable g μ
    rwa [← hrestrict]
  change (∫ y, (shiftedBinomialReportEstimator f y-θ)^2 ∂μ) = _
  rw [← hrestrict]
  change (∫ y in (s : Set Z), g y ∂μ) = _
  rw [setIntegral_finset s hi, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro y _
  rw [hs]
  change w y * (shiftedBinomialReportEstimator f (shiftedBinomialFeasibleEmbedding y)-θ)^2 = _
  rw [shiftedBinomialReportEstimator_embed]

/-- Exact integral formula on the finite support of the joint report. -/
theorem shiftedBinomialProductRisk_eq_integral (hL : ∀ i, 0 < L i) (p : ι → Icc (0:ℝ) 1)
    (f : (∀ i, FeasibleShiftedBin (n i) (L i)) → ℝ) (θ : ℝ) :
    (∫ y, (shiftedBinomialReportEstimator f y-θ)^2
      ∂(Measure.pi (fun i => shiftedBinomialLaw (n i) (L i) (hL i) (p i)))) =
      ∑ y, shiftedBinomialProductMass (fun i => p i) y * (f y-θ)^2 :=
  (shiftedBinomialProductRisk_integrable_eq_integral hL p f θ).2

end FormalDP
end
