import FormalDP.Probability.IID
import FormalDP.Privacy.ApproximateDP

/-!
# Privacy / approximate-DP categorical reconstruction

Formalization of `lem:private-sample-reconstruction`.  A mechanism `M` acting on the
raw data is turned into a mechanism on category sequences by reconstructing the data
record by record: the `i`-th record is drawn independently from `Q (c i)`, the
conditional law attached to the `i`-th label.  The reconstructed categorical mechanism
inherits the `(ε, δ)`-guarantee of `M`, and mixing the labels with probabilities `q`
produces exactly the output law of `M` under the frozen product law
`iidLaw (cellKernel Q ∘ₘ q) n` of `eq:frozen-conditional-model`.

The privacy proof couples two reconstructions that differ in a single label by sharing
all unchanged conditional draws: the two reconstructed datasets then differ in at most
one coordinate, so the eventwise inequality for `M` applies pointwise.  The integral
split of the two product laws at the changed coordinate is
`Measure.pi_update_lintegral` (heterogeneous case) together with the one-coordinate
replacement identity `lintegral_pi_update` derived from `pi_update_replace`.

Main declarations:

* `FormalDP.categoricalMechanism`, `FormalDP.categoricalMechanism_kernel`,
  `FormalDP.categoricalMechanism_apply_event`;
* `FormalDP.isApproxDP_categoricalMechanism`;
* `FormalDP.categoricalMechanism_bind_iidLaw`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace FormalDP

variable {C X Z : Type*} [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C]
  [MeasurableSpace X] [MeasurableSpace Z] {n : ℕ}

/-- The categorical mechanism: from a label sequence, each record is drawn
independently from the conditional law selected by its label, and the resulting
dataset is fed to `M`.  Its kernel is `M.kernel ∘ₖ cellDatasetKernel Q`. -/
def categoricalMechanism (M : Mechanism X Z n) (Q : C → Measure X)
    [∀ c, IsProbabilityMeasure (Q c)] : Mechanism C Z n where
  kernel := M.kernel ∘ₖ cellDatasetKernel (n := n) Q
  markov := inferInstance

theorem categoricalMechanism_kernel (M : Mechanism X Z n) (Q : C → Measure X)
    [∀ c, IsProbabilityMeasure (Q c)] :
    (categoricalMechanism M Q).kernel = M.kernel ∘ₖ cellDatasetKernel (n := n) Q := rfl

/-- The event probabilities of the categorical mechanism are the reconstruction
averages of the event probabilities of `M`. -/
theorem categoricalMechanism_apply_event (M : Mechanism X Z n) (Q : C → Measure X)
    [∀ c, IsProbabilityMeasure (Q c)] (c : Dataset C n) {A : Set Z}
    (hA : MeasurableSet A) :
    (categoricalMechanism M Q).kernel c A =
      ∫⁻ x, M.kernel x A ∂(Measure.pi (fun i => Q (c i))) := by
  rw [categoricalMechanism_kernel,
    Kernel.comp_apply' M.kernel (cellDatasetKernel (n := n) Q) c hA]
  rfl

/-- One-coordinate replacement form of `Measure.pi_update_lintegral`: the outer
product law may use the un-replaced value of the changed coordinate factor.  It is
the integral form of `pi_update_replace`. -/
theorem lintegral_pi_update {ν : Fin n → Measure X} [∀ i, IsProbabilityMeasure (ν i)]
    (i₀ : Fin n) (ρ : Measure X) [IsProbabilityMeasure ρ]
    (g : Dataset X n → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ x, g x ∂(Measure.pi (Function.update ν i₀ ρ))) =
      ∫⁻ y, (∫⁻ z, g (Function.update y i₀ z) ∂ρ) ∂(Measure.pi ν) := by
  classical
  have hmeas : Measurable (fun z : Dataset X n × X => Function.update z.1 i₀ z.2) := by
    apply measurable_pi_lambda
    intro j
    by_cases hj : j = i₀
    · subst hj
      simpa using (measurable_snd : Measurable (Prod.snd : Dataset X n × X → X))
    · simp only [Function.update_of_ne hj]
      exact (measurable_pi_apply j).comp measurable_fst
  calc
    (∫⁻ x, g x ∂(Measure.pi (Function.update ν i₀ ρ)))
        = ∫⁻ x, g x ∂(((Measure.pi ν).prod ρ).map
            (fun z : Dataset X n × X => Function.update z.1 i₀ z.2)) := by
          rw [pi_update_replace ν ρ i₀]
    _ = ∫⁻ z, g (Function.update z.1 i₀ z.2) ∂((Measure.pi ν).prod ρ) :=
          lintegral_map hg hmeas
    _ = ∫⁻ y, (∫⁻ z, g (Function.update y i₀ z) ∂ρ) ∂(Measure.pi ν) :=
          lintegral_prod _ (hg.comp hmeas).aemeasurable

/-- `lem:private-sample-reconstruction`, privacy part.  Reconstructing the data
from independently drawn cell records cannot degrade the `(ε, δ)`-guarantee, because
two label sequences that differ in one coordinate admit a coupling whose
reconstructions differ in at most one record.

The hypothesis `0 ≤ ε` is necessary, not cosmetic.  On the diagonal of the coupling
the two reconstructions coincide, and eventwise approximate DP is reflexive only for
nonnegative budgets (`isApproxDP_self`).  Without `0 ≤ ε` the statement is false: for
`X` a subsingleton and `n ≥ 1`, `IsApproxDP M ε δ` is vacuous (there are no adjacent
datasets), yet `categoricalMechanism M Q` may have adjacent label sequences whose
reconstructions are the same single dataset, where the event `A = univ` requires
`1 ≤ approxDPFactor ε + approxDPDefect δ`. -/
theorem isApproxDP_categoricalMechanism (M : Mechanism X Z n) (Q : C → Measure X)
    [∀ c, IsProbabilityMeasure (Q c)] {ε δ : ℝ}
    (hM : IsApproxDP M ε δ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    IsApproxDP (categoricalMechanism M Q) ε δ := by
  classical
  have hAMOC := (isApproxDP_iff_atMostOneChange M hε hδ).mp hM
  intro c c' hcc' A hA
  rw [categoricalMechanism_apply_event M Q c hA,
    categoricalMechanism_apply_event M Q c' hA]
  obtain ⟨i₀, _hne, hrest⟩ := hcc'
  -- the two reconstruction laws differ only in the `i₀` factor
  have hfam : (fun i : Fin n => Q (c i)) =
      Function.update (fun i : Fin n => Q (c' i)) i₀ (Q (c i₀)) := by
    funext j
    by_cases hj : j = i₀
    · subst hj; simp
    · rw [Function.update_of_ne hj, hrest j hj]
  rw [hfam]
  rw [lintegral_pi_update (ν := fun i : Fin n => Q (c' i)) (i₀ := i₀) (ρ := Q (c i₀))
    (g := fun x => M.kernel x A) (M.kernel.measurable_coe hA)]
  rw [Measure.pi_update_lintegral (R := fun i : Fin n => Q (c' i)) (i₀ := i₀)
    (g := fun x => M.kernel x A) (M.kernel.measurable_coe hA)]
  -- reconstructions that share the unchanged draws differ in at most one record
  have hpt (y : Dataset X n) (z z₁ : X) :
      M.kernel (Function.update y i₀ z) A ≤
        approxDPFactor ε * M.kernel (Function.update y i₀ z₁) A + approxDPDefect δ :=
    hAMOC _ _ (by
      intro i j hi hj
      have hi' : i = i₀ := by
        by_contra h
        exact hi (by simp only [Function.update_of_ne h])
      have hj' : j = i₀ := by
        by_contra h
        exact hj (by simp only [Function.update_of_ne h])
      rw [hi', hj']) A hA
  have hkey (y : Dataset X n) :
      (∫⁻ z, M.kernel (Function.update y i₀ z) A ∂(Q (c i₀)))
        ≤ approxDPFactor ε *
            (∫⁻ z, M.kernel (Function.update y i₀ z) A ∂(Q (c' i₀))) +
          approxDPDefect δ := by
    have hz (z₁ : X) :
        (∫⁻ z, M.kernel (Function.update y i₀ z) A ∂(Q (c i₀)))
          ≤ approxDPFactor ε * M.kernel (Function.update y i₀ z₁) A +
            approxDPDefect δ := by
      calc (∫⁻ z, M.kernel (Function.update y i₀ z) A ∂(Q (c i₀)))
          ≤ ∫⁻ z, (approxDPFactor ε * M.kernel (Function.update y i₀ z₁) A +
              approxDPDefect δ) ∂(Q (c i₀)) :=
            lintegral_mono fun z => hpt y z z₁
        _ = approxDPFactor ε * M.kernel (Function.update y i₀ z₁) A +
              approxDPDefect δ := by
            rw [lintegral_const, measure_univ, mul_one]
    calc (∫⁻ z, M.kernel (Function.update y i₀ z) A ∂(Q (c i₀)))
        = ∫⁻ _ : X, (∫⁻ z, M.kernel (Function.update y i₀ z) A ∂(Q (c i₀)))
            ∂(Q (c' i₀)) := by
          rw [lintegral_const, measure_univ, mul_one]
      _ ≤ ∫⁻ z₁, (approxDPFactor ε * M.kernel (Function.update y i₀ z₁) A +
            approxDPDefect δ) ∂(Q (c' i₀)) := lintegral_mono hz
      _ = approxDPFactor ε *
            (∫⁻ z, M.kernel (Function.update y i₀ z) A ∂(Q (c' i₀))) +
          approxDPDefect δ := by
          rw [lintegral_add_right _ measurable_const,
            lintegral_const_mul' _ _
              (by rw [approxDPFactor]; exact ENNReal.ofReal_ne_top),
            lintegral_const, measure_univ, mul_one]
  calc (∫⁻ y, (∫⁻ z, M.kernel (Function.update y i₀ z) A ∂(Q (c i₀)))
        ∂(Measure.pi (fun i => Q (c' i))))
      ≤ ∫⁻ y, (approxDPFactor ε *
            (∫⁻ z, M.kernel (Function.update y i₀ z) A ∂(Q (c' i₀))) +
          approxDPDefect δ) ∂(Measure.pi (fun i => Q (c' i))) :=
        lintegral_mono hkey
    _ = approxDPFactor ε *
          (∫⁻ y, (∫⁻ z, M.kernel (Function.update y i₀ z) A ∂(Q (c' i₀)))
            ∂(Measure.pi (fun i => Q (c' i)))) + approxDPDefect δ := by
        rw [lintegral_add_right _ measurable_const,
          lintegral_const_mul' _ _
            (by rw [approxDPFactor]; exact ENNReal.ofReal_ne_top),
          lintegral_const, measure_univ, mul_one]

/-- `lem:private-sample-reconstruction`, law part.  Drawing the labels iid from `q`
and reconstructing each record gives the same output law as running `M` on the frozen
product experiment `iidLaw (cellKernel Q ∘ₘ q) n` of `eq:frozen-conditional-model`. -/
theorem categoricalMechanism_bind_iidLaw (M : Mechanism X Z n) (Q : C → Measure X)
    [∀ c, IsProbabilityMeasure (Q c)] (q : Measure C) [IsProbabilityMeasure q] :
    (iidLaw q n).bind (categoricalMechanism M Q).kernel =
      (iidLaw (cellKernel Q ∘ₘ q) n).bind M.kernel := by
  calc (iidLaw q n).bind (categoricalMechanism M Q).kernel
      = (M.kernel ∘ₖ cellDatasetKernel (n := n) Q) ∘ₘ (iidLaw q n) := by
        rw [categoricalMechanism_kernel]
    _ = M.kernel ∘ₘ (cellDatasetKernel (n := n) Q ∘ₘ iidLaw q n) :=
        (Measure.comp_assoc (η := M.kernel) (κ := cellDatasetKernel (n := n) Q)
          (μ := iidLaw q n)).symm
    _ = M.kernel ∘ₘ iidLaw (cellKernel Q ∘ₘ q) n := by
        rw [cellDatasetKernel_iidLaw (R := Q) (n := n) q]
    _ = (iidLaw (cellKernel Q ∘ₘ q) n).bind M.kernel := rfl

end FormalDP

end
