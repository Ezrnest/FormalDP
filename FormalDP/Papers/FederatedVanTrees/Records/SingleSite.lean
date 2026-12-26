import FormalDP.Papers.FederatedVanTrees.Records.RecordRisk
import FormalDP.Privacy.RecordPrivacy

/-!
# Presenting a single channel as a one-site transcript

Only the likelihood and allocation specializations need this representation.
The direct single-site risk bound lives in the shared library.
-/

open MeasureTheory ProbabilityTheory

namespace FormalDP.DominatedSite

noncomputable section

variable {N p : ℕ} {D : Fin N → Type*} [∀ j, MeasurableSpace (D j)]
    {Y : Type*} [MeasurableSpace Y] {Θ : Set (E p)} {ρ : ℝ}

def recordSite (F : DominatedSite Θ D) :
    RecordSample Θ (fun (_ : Unit) (j : Fin N) => D j) := fun _ => F

def recordSiteKernel (K : Kernel (∀ j, D j) Y) : Kernel (Unit → ∀ j, D j) Y :=
  K.comap (Function.eval ()) (measurable_pi_apply _)

instance (K : Kernel (∀ j, D j) Y) [IsMarkovKernel K] : IsMarkovKernel (recordSiteKernel K) :=
  Kernel.IsMarkovKernel.comap _ _

variable (K : Kernel (∀ j, D j) Y) [IsMarkovKernel K]

/-- For a single site the posterior product property is automatic. -/
theorem recordSiteKernel_private (hK : IsSampleZCDP K ρ) :
    IsRecordTranscript (D := fun (_ : Unit) (j : Fin N) => D j)
      (recordSiteKernel K) (fun _ => ρ) := by
  constructor
  · rintro ⟨⟩ x y hxy _ a
    exact hK (x ()) (y ()) hxy a
  · intro ν _ A _
    have he : (⋂ i, A i) = A () := by
      ext z
      exact Set.mem_iInter.trans ⟨fun h => h (), fun h i => by cases i; exact h⟩
    simp only [he, Fintype.prod_unique]
    exact Filter.EventuallyEq.rfl

omit [IsMarkovKernel K] in
theorem recordSiteKernel_law (F : DominatedSite Θ D) {θ : E p} (hθ : θ ∈ Θ) :
    (Measure.pi ((recordSite F).law θ)).bind (recordSiteKernel K) = (F.law θ).bind K := by
  let : ∀ i, IsProbabilityMeasure ((recordSite F).law θ i) := (recordSite F).probability hθ
  have he : (Measure.pi ((recordSite F).law θ)).map (Function.eval ()) = F.law θ :=
    (measurePreserving_eval ((recordSite F).law θ) ()).map_eq
  ext s hs
  rw [Measure.bind_apply hs (recordSiteKernel K).aemeasurable, Measure.bind_apply hs K.aemeasurable,
    ← he, lintegral_map (K.measurable_coe hs) (measurable_pi_apply ())]
  rfl

theorem recordSite_budget (F : DominatedSite Θ D) (ρ : ℝ) (θ : E p) :
    heterogeneousTraceBudget (fun _ : Unit => N) (fun _ => ρ) ((recordSite F).info θ) =
    min (Matrix.trace (operatorMatrix p (F.information θ)))
        ((Real.exp (2 * ρ) - 1) * (N : ℝ) * ‖F.information θ‖) := by
  simp only [heterogeneousTraceBudget, Fintype.sum_unique, clientTraceCap, recordSite,
      RecordSample.info, ContinuousLinearEquiv.symm_apply_apply, min_comm]

end
end FormalDP.DominatedSite
