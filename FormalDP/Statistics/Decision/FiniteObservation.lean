import FormalDP.Statistics.Decision.Risk

/-!
# Unbounded targets from finitely many possible observations

Any randomized decision rule on a finite sample space is uniformly
likely to output a bounded value. Squared risk must therefore diverge
along any sequence on which the norm of the target tends to infinity.
No privacy condition is imposed.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
namespace FormalDP
variable {X Y Θ : Type*} [MeasurableSpace X] [Finite X]
    [NormedAddCommGroup Y] [MeasurableSpace Y] [BorelSpace Y]
    (K : Kernel X Y) [IsMarkovKernel K]

theorem finiteObservation_bounded_output {δ : ℝ≥0∞} (hδ : δ < 1) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ μ : Measure X, IsProbabilityMeasure μ →
      δ ≤ (μ.bind K) (Metric.closedBall 0 R) := by
  let A (n : ℕ) := Metric.closedBall (0 : Y) n
  have ha : Monotone A := fun _ _ h => Metric.closedBall_subset_closedBall (Nat.cast_le.mpr h)
  have he (x : X) : ∀ᶠ n in atTop, δ ≤ K x (A n) := by
    have ht := tendsto_measure_iUnion_atTop (μ := K x) ha
    rw [show (⋃ n, A n) = Set.univ from Metric.iUnion_closedBall_nat _, measure_univ] at ht
    exact (ht.eventually (lt_mem_nhds hδ)).mono fun _ h => h.le
  obtain ⟨n,hn⟩ := (eventually_all.mpr he).exists
  refine ⟨n, Nat.cast_nonneg _, fun μ hμ => ?_⟩
  rw [Measure.bind_apply measurableSet_closedBall K.aemeasurable]
  simpa only [lintegral_const,measure_univ,mul_one] using lintegral_mono (μ := μ) hn

theorem finiteObservation_risk_tail :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ μ : Measure X, IsProbabilityMeasure μ →
      ∀ y : Y, R ≤ ‖y‖ → ENNReal.ofReal ((‖y‖ - R)^2 / 2) ≤
        ∫⁻ u, ENNReal.ofReal (‖u - y‖^2) ∂μ.bind K := by
  obtain ⟨R,hR,hr⟩ := finiteObservation_bounded_output K
    (by norm_num : (1 / 2 : ℝ≥0∞) < 1)
  refine ⟨R,hR,fun μ hμ y hy => ?_⟩
  have hm : Measurable (fun u : Y => ENNReal.ofReal (‖u - y‖^2)) :=
    (show Continuous (fun u : Y => ‖u - y‖^2) by fun_prop).measurable.ennreal_ofReal
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2), ENNReal.ofReal_ofNat,
    div_eq_mul_one_div]
  refine le_trans (mul_le_mul_right ((hr μ hμ).trans (measure_mono ?_)) _)
    (mul_meas_ge_le_lintegral hm _)
  intro x hx
  have h1 : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall] using hx
  apply ENNReal.ofReal_le_ofReal
  refine pow_le_pow_left₀ (sub_nonneg.mpr hy) ?_ _
  have h2 := norm_sub_norm_le y x
  rw [norm_sub_rev] at h2
  linarith

theorem finiteObservation_risk_tendsto (μ : Θ → Measure X) [∀ θ, IsProbabilityMeasure (μ θ)]
    (ψ : Θ → Y) {l : Filter Θ} (h : Tendsto (fun θ => ‖ψ θ‖) l atTop) :
    Tendsto (fun θ => ∫⁻ u, ENNReal.ofReal (‖u - ψ θ‖^2) ∂(μ θ).bind K) l (𝓝 ∞) := by
  obtain ⟨R,_,hr⟩ := finiteObservation_risk_tail K
  have ht' : Tendsto (fun θ => (‖ψ θ‖ - R)^2 / 2) l atTop := by
    refine tendsto_atTop.mpr fun c => ?_
    filter_upwards [h.eventually (eventually_ge_atTop (c + R + 1))] with θ hθ
    change c + R + 1 ≤ ‖ψ θ‖ at hθ
    nlinarith [sq_nonneg (‖ψ θ‖ - R - 1)]
  have ht := ENNReal.tendsto_ofReal_atTop.comp ht'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_
    (Eventually.of_forall fun _ => le_top)
  filter_upwards [h.eventually (eventually_ge_atTop R)] with θ hθ
  exact hr _ inferInstance _ hθ

theorem finiteObservation_risk_unbounded (μ : Θ → Measure X) [∀ θ, IsProbabilityMeasure (μ θ)]
    (ψ : Θ → Y) {U : Set Θ} (h : ¬ Bornology.IsBounded (ψ '' U)) :
    (⨆ θ ∈ U, ∫⁻ u, ENNReal.ofReal (‖u - ψ θ‖^2) ∂(μ θ).bind K) = ∞ := by
  obtain ⟨R,hR,hr⟩ := finiteObservation_risk_tail K
  let r := ⨆ θ ∈ U, ∫⁻ u, ENNReal.ofReal (‖u - ψ θ‖^2) ∂(μ θ).bind K
  by_contra hn
  apply h
  refine (Metric.isBounded_iff_subset_closedBall (0 : Y)).mpr ⟨R + Real.sqrt (2 * r.toReal), ?_⟩
  rintro _ ⟨θ,hθ,rfl⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  rcases le_total ‖ψ θ‖ R with hle|hle
  · exact hle.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  have hl : ENNReal.ofReal ((‖ψ θ‖ - R)^2 / 2) ≤ r :=
    (hr (μ θ) inferInstance _ hle).trans (le_iSup₂_of_le θ hθ le_rfl)
  have he := (ENNReal.ofReal_le_iff_le_toReal hn).mp hl
  have hc : ‖ψ θ‖ - R ≤ Real.sqrt (2 * r.toReal) :=
    Real.le_sqrt_of_sq_le (by change _ ≤ r.toReal at he; linarith)
  linarith

end FormalDP
end
