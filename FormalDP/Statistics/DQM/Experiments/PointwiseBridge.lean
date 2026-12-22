import FormalDP.Statistics.DQM.Experiments.ProductKernel

/-!
# Statistics / DQM / Experiments / PointwiseBridge

Open-domain DQM models give pointwise differentiability in quadratic mean for extended kernels.
-/

section

/-! Existing open-domain models satisfy the pointwise kernel DQM interface. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
namespace FormalDP.DQMDensityModel
variable {p : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X} {U : Set (E p)}
    (M : DQMDensityModel μ U)

/-- The actual extended experiment satisfies pointwise DQM at every original parameter. -/
def extendedKernel_dqmAt (θ₀ θ : U) :
    KernelDQMAt μ (M.extendedKernel θ₀) (M.extendedScore θ₀ θ.val).toFun θ.val where
  sqrtMap := M.sqrtDensityMap
  derivative := M.derivative θ
  law := by
    filter_upwards [M.open_domain.mem_nhds θ.property] with t ht
    rw [M.extendedKernel_law θ₀ ⟨t, ht⟩]
    apply withDensity_congr_ae
    filter_upwards [M.sqrtDensityMap_eq ⟨t, ht⟩] with x hx
    apply congrArg (fun q : ℝ≥0 => (q : ℝ≥0∞))
    apply NNReal.eq
    change (M.density t x : ℝ) = (M.sqrtDensityMap t x)^2
    rw [hx, Real.sq_sqrt (NNReal.coe_nonneg _)]
  nonnegative := by
    filter_upwards [M.open_domain.mem_nhds θ.property] with t ht
    filter_upwards [M.sqrtDensityMap_eq ⟨t, ht⟩] with x hx
    rw [hx]
    exact Real.sqrt_nonneg _
  dqm := M.dqm θ
  derivative_eq := by
    intro b
    rw [M.extendedScore_eq θ₀ θ]
    filter_upwards [M.derivative_eq θ b, M.sqrtDensityMap_eq θ] with x hd hs
    rw [hd, hs]
/-- The existing model supplies the existential pointwise witness used by the support theorem. -/
theorem extendedKernel_dqmAt_exists (θ₀ θ : U) :
    Nonempty (KernelDQMAt μ (M.extendedKernel θ₀) (M.extendedScore θ₀ θ.val).toFun θ.val) :=
  ⟨M.extendedKernel_dqmAt θ₀ θ⟩
end FormalDP.DQMDensityModel
end

end
