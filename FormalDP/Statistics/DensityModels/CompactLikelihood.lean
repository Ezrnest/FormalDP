import FormalDP.Statistics.DensityModels.LocalLikelihood
import FormalDP.Statistics.VanTrees.BoundaryRisk
import FormalDP.Statistics.VanTrees.LogFisher
import FormalDP.Statistics.Scores.Truncation

/-!
# Compact-domain likelihoods under Assumption 1

The supplied model needs no normalized extension, no differentiability
outside the parameter set and no derivatives of a transcript. It uses
finite diagonal moments of the original log gradients. The prescribed
laws and information are preserved throughout the interior.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
open Filter Topology
variable {p : ℕ} {Y : Type*} [MeasurableSpace Y] {Θ : Set (E p)}

/-- Local hypotheses for one raw record in Assumption 1(i)–(iii).
Interchange only concerns differentiation of the normalizing integral.
Continuity at the boundary suffices for the use of the likelihood there. -/
structure CompactLikelihood (Θ : Set (E p)) (Y : Type*) [MeasurableSpace Y] where
  ref : Measure Y
  [sigma : SigmaFinite ref]
  density : E p → Y → ℝ≥0
  measurable : Measurable (fun z : E p × Y => density z.1 z.2)
  probability : ∀ θ ∈ Θ, IsProbabilityMeasure (ref.withDensity (fun y => (density θ y : ℝ≥0∞)))
  smooth : ∀ᵐ y ∂ref, ContDiffOn ℝ 1 (fun θ => (density θ y : ℝ)) Θ
  finite : ∀ θ ∈ interior Θ, FiniteFisher (ref.withDensity (fun y => (density θ y : ℝ≥0∞)))
    (fun y => gradient (fun x => Real.log (density x y : ℝ)) θ)
  interchange : ∀ θ ∈ interior Θ, HasGradientAt (fun x => ∫ y, (density x y : ℝ) ∂ref)
    (∫ y, gradient (fun x => (density x y : ℝ)) θ ∂ref) θ

attribute [instance] CompactLikelihood.sigma

namespace CompactLikelihood
variable (M : CompactLikelihood Θ Y)

def law (θ : E p) := M.ref.withDensity (fun y => (M.density θ y : ℝ≥0∞))

def logGradient (θ : E p) (y : Y) := gradient (fun x => Real.log (M.density x y : ℝ)) θ

def information (θ : E p) := scoreInformation (M.law θ) (M.logGradient θ)

theorem measurable_at (θ) : Measurable (M.density θ) :=
  M.measurable.comp measurable_prodMk_left

theorem differentiable :
    ∀ᵐ y ∂M.ref, ∀ θ ∈ interior Θ, DifferentiableAt ℝ (fun x => (M.density x y : ℝ)) θ :=
  M.smooth.mono fun _ hy _ hθ =>
    hy.differentiableOn_one.differentiableAt (mem_interior_iff_mem_nhds.mp hθ)

theorem energy (θ) (hθ : θ ∈ interior Θ) :
    Integrable (fun y => ‖gradient (fun x => (M.density x y : ℝ)) θ‖^2 / (M.density θ y : ℝ))
      M.ref :=
  density_energy_of_finiteFisher M.ref (fun y x => M.density x y) (fun _ => θ)
    (M.measurable_at θ) (M.differentiable.mono fun _ h => h θ hθ) (M.finite θ hθ)

variable (h : (interior Θ).Nonempty)

/-- Only the interior is needed for score calculus. -/
def localModel : LocalLikelihood (interior Θ) Y where
  ref := M.ref
  open_domain := isOpen_interior
  anchor := ⟨h.choose, h.choose_spec⟩
  density := M.density
  measurable := M.measurable
  probability θ hθ := M.probability θ (interior_subset hθ)
  diff := M.differentiable
  energy := M.energy

def experiment : RegularExperiment (interior Θ) Y :=
  (M.localModel h).experiment M.interchange

theorem experiment_law {θ : E p} (hθ : θ ∈ interior Θ) :
    (M.experiment h).law θ = M.law θ :=
  (M.localModel h).experiment_law M.interchange hθ

theorem experiment_score {θ : E p} (hθ : θ ∈ interior Θ) :
    ((M.experiment h).score θ).toFun =ᵐ[M.law θ] M.logGradient θ :=
  (M.localModel h).experiment_score M.interchange hθ

theorem experiment_fisher {θ : E p} (hθ : θ ∈ interior Θ) :
    fisherInformation ((M.experiment h).score θ) = M.information θ := by
  have he := M.experiment_score h hθ
  unfold information
  rw [← M.experiment_law h hθ] at he ⊢
  exact fisher_eq_scoreInformation _ he

theorem logGradient_memLp {θ : E p} (hθ : θ ∈ interior Θ) :
    MemLp (M.logGradient θ) 2 (M.law θ) := by
  let h' : (interior Θ).Nonempty := ⟨θ,hθ⟩
  have hm := (M.localModel h').logScore_memLp hθ
  exact hm.ae_eq (M.experiment_score h' hθ)

/-- The literal log score is centered at every interior parameter. -/
theorem centered {θ : E p} (hθ : θ ∈ interior Θ) :
    ∫ y, M.logGradient θ y ∂M.law θ = 0 := by
  let h' : (interior Θ).Nonempty := ⟨θ,hθ⟩
  rw [← integral_congr_ae (M.experiment_score h' hθ)]
  exact (M.localModel h').centered M.interchange hθ

/-- Slices of the original density are bounded on a compact domain,
including limits as one approaches the boundary. -/
theorem experiment_bounded (hΘ : IsCompact Θ) (q : E p → ℝ≥0) :
    (M.experiment h).BoundedOnPrior q := by
  change ∀ᵐ y ∂M.ref, ∃ C : ℝ≥0, ∀ θ, q θ ≠ 0 →
    (M.localModel h).version ((M.localModel h).parameter θ) y ≤ C
  have he : ∀ᵐ y ∂M.ref, (fun θ => (M.localModel h).version θ y) = (fun θ => M.density θ y) :=
    (M.localModel h).version_ae
  filter_upwards [M.smooth, he] with y hy hey
  obtain ⟨C,hC⟩ := hΘ.exists_bound_of_continuousOn hy.continuousOn
  refine ⟨C.toNNReal, fun θ _ => ?_⟩
  rw [congrFun hey]
  have h' := hC _ (interior_subset ((M.localModel h).parameter_mem θ))
  rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)] at h'
  exact_mod_cast h'.trans (Real.le_coe_toNNReal C)

/-- Pointwise raw score regularity in Assumption 1(ii)–(iii).
This can be used at a boundary point as well. -/
structure RegularAt (θ : E p) : Prop where
  mem : θ ∈ Θ
  memLp : MemLp (M.logGradient θ) 2 (M.law θ)
  centered : ∫ y, M.logGradient θ y ∂M.law θ = 0

/-- Finite diagonal moments suffice once the score has a mean. -/
theorem regularAt_of_moments {θ : E p} (hθ : θ ∈ Θ)
    (hi : Integrable (M.logGradient θ) (M.law θ))
    (hc : ∫ y, M.logGradient θ y ∂M.law θ = 0)
    (hf : FiniteFisher (M.law θ) (M.logGradient θ)) : M.RegularAt θ :=
  ⟨hθ,(memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mpr hf.integrable_norm_sq,hc⟩

/-- Interior regularity follows from the raw likelihood assumptions. -/
theorem regularAt_of_interior {θ : E p} (hθ : θ ∈ interior Θ) : M.RegularAt θ :=
  ⟨interior_subset hθ, M.logGradient_memLp hθ, M.centered hθ⟩

def pointScore {θ : E p} (hr : M.RegularAt θ) : Score (M.law θ) p :=
  ⟨M.logGradient θ, hr.memLp, hr.centered⟩

theorem pointScore_fisher {θ : E p} (hr : M.RegularAt θ) :
    fisherInformation (M.pointScore hr) = M.information θ :=
  fisher_eq_scoreInformation _ Filter.EventuallyEq.rfl

theorem pointScore_covariance {θ : E p} (hr : M.RegularAt θ) :
    operatorMatrix p (M.information θ) = coordinateCovarianceMatrix (M.logGradient θ) (M.law θ) := by
  letI : IsProbabilityMeasure (M.law θ) := M.probability θ hr.mem
  ext i j
  rw [information, scoreInformation_apply, coordinateCovarianceMatrix_apply hr.memLp, hr.centered]
  simp only [inner_zero_left, zero_mul, sub_zero, EuclideanSpace.inner_basisFun_real]

/-- Raw-score regularity, including the covariance identity. -/
theorem information_eq_covariance {θ : E p} (hθ : θ ∈ interior Θ) :
    operatorMatrix p (M.information θ) = coordinateCovarianceMatrix (M.logGradient θ) (M.law θ) :=
  M.pointScore_covariance (M.regularAt_of_interior hθ)

end CompactLikelihood
end FormalDP
end
