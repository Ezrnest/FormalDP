import FormalDP.Statistics.DensityModels.RegularExperiment
import FormalDP.Statistics.Scores.Pullback

/-!
# Measurable sampling kernels and affine submodels

Reparameterizing a raw experiment by an affine map preserves
regularity. No positivity or invertibility condition is imposed on the map.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP

/-- A common jointly measurable density gives a measurable family of laws. -/
theorem measurable_of_density {Θ Y : Type*} [MeasurableSpace Θ] [MeasurableSpace Y]
    {ν : Measure Y} [SFinite ν] (μ : Θ → Measure Y) (f : Θ → Y → ℝ≥0)
    (hf : Measurable (fun z : Θ × Y => f z.1 z.2))
    (h : ∀ θ, ν.withDensity (fun y => (f θ y : ℝ≥0∞)) = μ θ) :
    Measurable μ := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp_rw [← h, withDensity_apply _ hs]
  exact Measurable.lintegral_prod_right (ν := ν.restrict s)
    (f := fun θ y => (f θ y : ℝ≥0∞)) hf.coe_nnreal_ennreal

namespace RegularExperiment
variable {p d : ℕ} {Y : Type*} [MeasurableSpace Y] {U : Set (E p)} {V : Set (E d)}
    (F : RegularExperiment U Y) (L : E d →L[ℝ] E p) (hL : Set.MapsTo L V U)

def submodel : RegularExperiment V Y where
  ref := F.ref
  law := ⟨fun θ => F.law (L θ), F.law.measurable.comp L.continuous.measurable⟩
  markov := ⟨fun θ => (inferInstance : IsProbabilityMeasure (F.law (L θ)))⟩
  score θ := (F.score (L θ)).pullback L
  measurable_score := L.adjoint.continuous.measurable.comp (F.measurable_score.comp
    ((L.continuous.measurable.comp measurable_fst).prodMk measurable_snd))
  density θ := F.density (L θ)
  measurable_density := F.measurable_density.comp
    ((L.continuous.measurable.comp measurable_fst).prodMk measurable_snd)
  withDensity θ := F.withDensity (L θ)
  deriv θ hθ y b := by
    change HasLineDerivAt ℝ (fun x => (F.density (L x) y : ℝ))
      ((F.density (L θ) y : ℝ) * ⟪L.adjoint ((F.score (L θ)).toFun y), b⟫) θ b
    rw [L.adjoint_inner_left]
    simpa only [HasLineDerivAt, map_add, map_smul] using F.deriv (L θ) (hL hθ) y (L b)

theorem submodel_fisher (θ) :
    fisherInformation ((F.submodel L hL).score θ) =
      L.adjoint.comp ((fisherInformation (F.score (L θ))).comp L) := by
  exact (F.score (L θ)).pullback_fisher L

theorem submodel_matrix (θ) :
    operatorMatrix d (fisherInformation ((F.submodel L hL).score θ)) =
      (rectangularOperatorMatrix L).transpose *
        operatorMatrix p (fisherInformation (F.score (L θ))) * rectangularOperatorMatrix L := by
  rw [submodel_fisher, operatorMatrix_rectangular_congruence]

/-- Translation preserves the raw sample space and the dominating measure. -/
def translate (a : E p) : RegularExperiment ((fun x => a + x) ⁻¹' U) Y where
  ref := F.ref
  law := ⟨fun θ => F.law (a + θ), F.law.measurable.comp (measurable_const.add measurable_id)⟩
  markov := ⟨fun θ => inferInstanceAs (IsProbabilityMeasure (F.law (a + θ)))⟩
  score θ := F.score (a + θ)
  measurable_score := F.measurable_score.comp
    ((measurable_const.add measurable_fst).prodMk measurable_snd)
  density θ := F.density (a + θ)
  measurable_density := F.measurable_density.comp
    ((measurable_const.add measurable_fst).prodMk measurable_snd)
  withDensity θ := F.withDensity (a + θ)
  deriv θ hθ y b := by
    change HasLineDerivAt ℝ (fun x => (F.density (a + x) y : ℝ))
      ((F.density (a + θ) y : ℝ) * ⟪(F.score (a + θ)).toFun y,b⟫) θ b
    simpa only [HasLineDerivAt, add_assoc] using F.deriv (a + θ) hθ y b

variable (a : E p) (h : Set.MapsTo (fun x => a + L x) V U)

/-- Reparameterize by θ = a + L u on the stated domain. -/
def affineSubmodel : RegularExperiment V Y :=
  (F.translate a).submodel L h

theorem affineSubmodel_law (u : E d) :
    (F.affineSubmodel L a h).law u = F.law (a + L u) := rfl

theorem affineSubmodel_score (u : E d) :
    (F.affineSubmodel L a h).score u = (F.score (a + L u)).pullback L := rfl

variable {Z : Type*} [MeasurableSpace Z] (K : Kernel Y Z) [IsMarkovKernel K]

theorem affineSubmodel_trace (u : E d) :
    ((F.affineSubmodel L a h).score u).channelTrace K ≤
      (F.score (a + L u)).channelTrace K :=
  (F.score (a + L u)).pullback_trace_le L K

theorem affineSubmodel_trace_equiv (T : E d ≃L[ℝ] E p)
    (ht : Set.MapsTo (fun x => a + T x) V U) (u : E d) :
    ((F.affineSubmodel T.toContinuousLinearMap a ht).score u).channelTrace K =
      (F.score (a + T u)).channelTrace K :=
  (F.score (a + T u)).pullback_trace_equiv K T

end RegularExperiment
end FormalDP
end
