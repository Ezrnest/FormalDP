import FormalDP.Statistics.VanTrees.TestRisk
import FormalDP.Statistics.VanTrees.LogFisher

/-!
# Compact domains for van Trees inequalities

A continuous nonnegative density concentrated on a closed set vanishes
on its boundary. For C¹ targets defined only on a compact domain the mean
derivative exists and is independent of every off-domain choice. Local
derivative fields suffice, even when the boundary has no unique tangent.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
open Filter Topology
section
variable {p d : ℕ} {Θ : Set (E p)} (q : E p → ℝ≥0)
    (hc : ContDiff ℝ 1 (fun θ => (q θ : ℝ)))
local notation "πq" => Measure.withDensity volume (fun θ => (q θ : ℝ≥0∞))
include hc

/-- Concentration on a closed set implies topological support there. -/
theorem prior_tsupport_of_ae (hΘ : IsClosed Θ) (hπ : ∀ᵐ θ ∂πq, θ ∈ Θ) :
    tsupport q ⊆ Θ := by
  have hq := measurable_coe_nnreal_real_iff.mp hc.continuous.measurable
  have hopen : IsOpen (Function.support q) := by
    simpa [Function.support] using isOpen_ne_fun hc.continuous (continuous_const (y := (0 : ℝ)))
  rw [ae_withDensity_iff hq.coe_nnreal_ennreal] at hπ
  refine closure_minimal (fun x hx => ?_) hΘ
  by_contra hn
  refine (hopen.inter hΘ.isOpen_compl).measure_ne_zero (volume : Measure (E p))
    ⟨x,hx,hn⟩ ?_
  apply compl_mem_ae_iff.mp
  filter_upwards [hπ] with y hy h
  exact h.2 (hy (by simpa using h.1))

theorem prior_ae_interior (hs : tsupport q ⊆ Θ) : ∀ᵐ θ ∂πq, θ ∈ interior Θ := by
  have hq := measurable_coe_nnreal_real_iff.mp hc.continuous.measurable
  rw [ae_withDensity_iff hq.coe_nnreal_ennreal]
  filter_upwards [] with θ hθ
  exact prior_support_subset_interior q hc hs (by simpa using hθ)

theorem prior_zero_frontier (hs : tsupport q ⊆ Θ) {θ} (hθ : θ ∈ frontier Θ) : q θ = 0 := by
  by_contra hz
  exact hθ.2 (prior_support_subset_interior q hc hs hz)

variable [IsProbabilityMeasure (volume.withDensity (fun θ => (q θ : ℝ≥0∞)))]
    (hs : tsupport q ⊆ Θ)
include hs

/-- A probability prior on the domain also provides an anchor for local
experiments used on the interior. -/
theorem prior_interior_nonempty : (interior Θ).Nonempty :=
  (prior_ae_interior q hc hs).exists

/-- Compactness makes the derivative integrable for a C¹ target on the
given set. Only interior points matter for the prior integral. -/
theorem compact_prior_integrable_fderiv (hΘ : IsCompact Θ) {ψ : E p → E d}
    (hψ : ContDiffOn ℝ 1 ψ Θ) : Integrable (fderiv ℝ ψ) πq := by
  have hπ := prior_ae_interior q hc hs
  suffices hh : IntegrableOn (fderiv ℝ ψ) Θ πq by
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem
      (hπ.mono fun _ hx => interior_subset hx)] at hh
  refine hΘ.induction_on (p := fun s => IntegrableOn (fderiv ℝ ψ) s πq)
    (by simp) (fun _ _ h hu => hu.mono_set h) (fun _ _ => IntegrableOn.union) ?_
  intro x hx
  obtain ⟨u,hu,_,g,hg,hc'⟩ :=
    (contDiffOn_succ_iff_hasFDerivWithinAt (n := 0) (by simp)).mp
      (by simpa using hψ : ContDiffOn ℝ (0 + 1) ψ Θ) x hx
  rw [Set.insert_eq_of_mem hx] at hu
  obtain ⟨v,hv,hvu⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hu
  obtain ⟨r,hr,hv'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hv
  let S := Metric.closedBall x (r/2) ∩ Θ
  have hS : S ⊆ u := (Set.inter_subset_inter_left Θ
    ((Metric.closedBall_subset_closedBall (half_le_self hr.le)).trans hv')).trans hvu
  have hSc : IsCompact S := (isCompact_closedBall x (r/2)).inter_right hΘ.isClosed
  refine ⟨S, mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    ⟨_, Metric.closedBall_mem_nhds x (half_pos hr), Set.Subset.rfl⟩, ?_⟩
  have hi : IntegrableOn g S πq := (hc'.continuousOn.mono hS).integrableOn_compact hSc
  refine Integrable.congr hi ?_
  filter_upwards [ae_restrict_mem hSc.measurableSet, ae_restrict_of_ae hπ] with y hy hy'
  have hu' : u ∈ 𝓝 y := by
    have hh := Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr
      (lt_of_le_of_lt (Metric.mem_closedBall.mp hy.1) (half_lt_self hr)))
    exact mem_of_superset (inter_mem hh (mem_interior_iff_mem_nhds.mp hy'))
      ((Set.inter_subset_inter_left Θ (Metric.ball_subset_closedBall.trans hv')).trans hvu)
  exact ((hg y (hS hy)).hasFDerivAt hu').fderiv.symm

omit [IsProbabilityMeasure (volume.withDensity (fun θ => (q θ : ℝ≥0∞)))] in
/-- The mean derivative of any extension agrees with the original. -/
theorem prior_fderiv_congr {ψ φ : E p → E d} (he : Set.EqOn ψ φ Θ) :
    fderiv ℝ ψ =ᵐ[πq] fderiv ℝ φ := by
  filter_upwards [prior_ae_interior q hc hs] with θ hθ
  exact Filter.EventuallyEq.fderiv_eq (he.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.mp hθ))

/-- A target prescribed on the compact set can always be used in a
measurable estimation problem. Both its values and derivative under the
prior are independent of the extension. -/
theorem compact_prior_target (hΘ : IsCompact Θ) {ψ : E p → E d}
    (hψ : ContDiffOn ℝ 1 ψ Θ) :
    ∃ φ : E p → E d, Measurable φ ∧ DifferentiableOn ℝ φ (tsupport q) ∧
      Integrable (fderiv ℝ φ) πq ∧ φ =ᵐ[πq] ψ ∧ fderiv ℝ φ =ᵐ[πq] fderiv ℝ ψ := by
  classical
  let φ := Θ.piecewise ψ (fun _ => 0)
  have he : Set.EqOn φ ψ Θ := fun x hx => Set.piecewise_eq_of_mem _ _ _ hx
  have hd := prior_fderiv_congr q hc hs he
  exact ⟨φ, hψ.continuousOn.measurable_piecewise continuousOn_const hΘ.measurableSet,
    (hψ.differentiableOn_one.congr he).mono hs,
    (compact_prior_integrable_fderiv q hc hs hΘ hψ).congr hd.symm,
    (prior_ae_interior q hc hs).mono fun _ h => he (interior_subset h), hd⟩


end

/-- Assumption 1(iv)–(vi) on the original parameter set. Finiteness is
stated using the ordinary diagonal moments of the log-density gradient. -/
structure CompactPrior {p : ℕ} (Θ : Set (E p)) where
  compact : IsCompact Θ
  density : E p → ℝ≥0
  [probability : IsProbabilityMeasure (volume.withDensity (fun θ => (density θ : ℝ≥0∞)))]
  concentrated : ∀ᵐ θ ∂volume.withDensity (fun θ => (density θ : ℝ≥0∞)), θ ∈ Θ
  smooth : ContDiff ℝ 1 (fun θ => (density θ : ℝ))
  finite : FiniteFisher (volume.withDensity (fun θ => (density θ : ℝ≥0∞)))
    (gradient (fun x => Real.log (density x : ℝ)))

namespace CompactPrior
variable {p : ℕ} {Θ : Set (E p)} (π : CompactPrior Θ)

def law : Measure (E p) := volume.withDensity (fun θ => (π.density θ : ℝ≥0∞))

instance : IsProbabilityMeasure π.law := π.probability

attribute [instance] CompactPrior.probability

theorem support : tsupport π.density ⊆ Θ :=
  prior_tsupport_of_ae π.density π.smooth π.compact.isClosed π.concentrated

theorem inside : Function.support π.density ⊆ interior Θ :=
  prior_support_subset_interior π.density π.smooth π.support

theorem hasCompactSupport : HasCompactSupport π.density :=
  π.compact.of_isClosed_subset (isClosed_tsupport _) π.support

theorem ae_interior : ∀ᵐ θ ∂π.law, θ ∈ interior Θ :=
  prior_ae_interior π.density π.smooth π.support

include π in
theorem nonempty : (interior Θ).Nonempty := π.ae_interior.exists

theorem energy :
    Integrable (fun θ => ‖gradient (fun x => (π.density x : ℝ)) θ‖^2 / (π.density θ : ℝ)) volume :=
  prior_energy_of_finiteFisher π.density π.smooth π.finite

def score : Score π.law p := c1PriorScore π.density π.smooth π.energy

/-- Prior information in terms of the original density, without the
normalizations used by the score construction. -/
def information := operatorMatrix p (scoreInformation π.law
  (gradient (fun x => Real.log (π.density x : ℝ))))

theorem fisher : operatorMatrix p (fisherInformation π.score) = π.information :=
  congrArg (operatorMatrix p) (c1PriorScore_log_fisher π.density π.smooth π.energy)

theorem posDef : π.information.PosDef := by
  rw [← π.fisher]
  exact c1Prior_fisher_posDef π.density π.smooth π.energy

end CompactPrior

end FormalDP
end
