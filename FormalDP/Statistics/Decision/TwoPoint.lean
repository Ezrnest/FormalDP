import FormalDP.Statistics.Decision.Risk

/-!
# Two-point risk bounds from partial agreement

A common submeasure of two observation laws yields its total mass
times one quarter of squared target separation. Coupling the raw inputs
on a measurable event gives such a submeasure after any Markov kernel.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
variable {Y Z X Ω : Type*} [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSpace Ω]

theorem bind_measure_mono {P Q : Measure X} (h : P ≤ Q) (K : Kernel X Z) :
    P.bind K ≤ Q.bind K := by
  refine Measure.le_iff.mpr fun s hs => ?_
  rw [Measure.bind_apply hs K.aemeasurable, Measure.bind_apply hs K.aemeasurable]
  exact lintegral_mono' h le_rfl

theorem coupled_submeasure (P : Measure Ω) {f g : Ω → X} (hf : Measurable f) (hg : Measurable g)
    {A : Set Ω} (hA : MeasurableSet A) (he : Set.EqOn f g A) (K : Kernel X Z) [IsMarkovKernel K] :
    ∃ ν : Measure Z, ν Set.univ = P A ∧ ν ≤ (P.map f).bind K ∧ ν ≤ (P.map g).bind K := by
  let Q := (P.restrict A).map f
  refine ⟨Q.bind K, ?_, bind_measure_mono (Measure.map_mono Measure.restrict_le_self hf) _, ?_⟩
  · rw [Measure.bind_apply MeasurableSet.univ K.aemeasurable]
    simp only [measure_univ, lintegral_const, one_mul, Q, Measure.map_apply hf MeasurableSet.univ,
      Set.preimage_univ, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  · have hh : Q = (P.restrict A).map g :=
      Measure.map_congr ((ae_restrict_mem hA).mono fun _ h => he h)
    rw [hh]
    exact bind_measure_mono (Measure.map_mono Measure.restrict_le_self hg) _

variable [NormedAddCommGroup Y] [MeasurableSpace Y] [BorelSpace Y]

theorem twoPoint_overlap {ν P Q : Measure Z} (hP : ν ≤ P) (hQ : ν ≤ Q)
    (u v : Y) {δ : Z → Y} (hδ : Measurable δ) :
    ENNReal.ofReal (‖u - v‖^2 / 4) * ν Set.univ ≤
      max (∫⁻ z, ENNReal.ofReal (‖δ z - u‖^2) ∂P)
          (∫⁻ z, ENNReal.ofReal (‖δ z - v‖^2) ∂Q) := by
  apply (ENNReal.mul_le_mul_iff_right (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)).mp
  rw [two_mul, two_mul, ← add_mul]
  have hm : Measurable (fun z => ENNReal.ofReal (‖δ z - u‖^2)) :=
    ((show Continuous (fun y : Y => ‖y - u‖^2) by fun_prop).measurable.comp hδ).ennreal_ofReal
  refine le_trans ?_ (add_le_add
    ((lintegral_mono' hP le_rfl).trans (le_max_left _ _))
    ((lintegral_mono' hQ le_rfl).trans (le_max_right _ _)))
  rw [← lintegral_add_left hm, ← lintegral_const]
  refine lintegral_mono fun z => ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have ht : ‖u - v‖ ≤ ‖δ z - u‖ + ‖δ z - v‖ := by
    simpa [dist_eq_norm, norm_sub_rev u (δ z)] using dist_triangle u (δ z) v
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) ht 2, sq_nonneg (‖δ z - u‖ - ‖δ z - v‖)]

theorem twoPoint_coupled (P : Measure Ω) {f g : Ω → X} (hf : Measurable f) (hg : Measurable g)
    {A : Set Ω} (hA : MeasurableSet A) (he : Set.EqOn f g A)
    (K : Kernel X Z) [IsMarkovKernel K] (u v : Y) {δ : Z → Y} (hδ : Measurable δ) :
    ENNReal.ofReal (‖u - v‖^2 / 4) * P A ≤
      max (∫⁻ z, ENNReal.ofReal (‖δ z - u‖^2) ∂(P.map f).bind K)
          (∫⁻ z, ENNReal.ofReal (‖δ z - v‖^2) ∂(P.map g).bind K) := by
  obtain ⟨ν,hν,h₁,h₂⟩ := coupled_submeasure P hf hg hA he K
  rw [← hν]
  exact twoPoint_overlap h₁ h₂ u v hδ

/-- If separated target pairs have sampling representations that
eventually agree almost surely, the full two-point bound holds for every
randomized statistic and measurable decision based on it. -/
theorem twoPoint_coupled_limit {Θ : Type*} [MeasurableEq X]
    (P : Θ → Measure X) (U : Set Θ) (ψ : Θ → Y)
    {θ ξ : ℕ → Θ} (hθ : ∀ k, θ k ∈ U) (hξ : ∀ k, ξ k ∈ U)
    (Q : Measure Ω) [IsProbabilityMeasure Q]
    {f g : ℕ → Ω → X} (hf : ∀ k, Measurable (f k)) (hg : ∀ k, Measurable (g k))
    (h₁ : ∀ k, Q.map (f k) = P (θ k)) (h₂ : ∀ k, Q.map (g k) = P (ξ k))
    (he : ∀ᵐ ω ∂Q, ∀ᶠ k in Filter.atTop, f k ω = g k ω)
    {r : ℝ} (hr : ∀ k, r ≤ ‖ψ (θ k) - ψ (ξ k)‖^2 / 4)
    (K : Kernel X Z) [IsMarkovKernel K] {δ : Z → Y} (hδ : Measurable δ) :
    ENNReal.ofReal r ≤ ⨆ t ∈ U, ∫⁻ z, ENNReal.ofReal (‖δ z - ψ t‖^2) ∂(P t).bind K := by
  let A (m : ℕ) := ⋂ k ≥ m, {ω | f k ω = g k ω}
  have hm (m : ℕ) : MeasurableSet (A m) := MeasurableSet.iInter fun k =>
    MeasurableSet.iInter fun _ => measurableSet_eq_fun (hf k) (hg k)
  have hA : Monotone A := fun _ _ h ω hω => Set.mem_iInter₂.mpr fun k hk =>
    Set.mem_iInter₂.mp hω k (h.trans hk)
  have hu : (⋃ m, A m) =ᵐ[Q] Set.univ := by
    filter_upwards [he] with ω hω
    obtain ⟨m,h⟩ := Filter.eventually_atTop.mp hω
    have hw : ω ∈ A m := Set.mem_iInter₂.mpr fun k hk => h k hk
    exact ⟨fun _ => Set.mem_univ ω, fun _ => Set.mem_iUnion.mpr ⟨m, hw⟩⟩
  have ht := tendsto_measure_iUnion_atTop (μ := Q) hA
  rw [measure_congr hu,measure_univ] at ht
  have hl := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal r) ht (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_one] at hl
  refine le_of_tendsto hl (Filter.Eventually.of_forall fun m => le_trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal (hr m)) _) ?_)
  refine le_trans ?_
    (max_le (le_iSup₂_of_le (θ m) (hθ m) le_rfl) (le_iSup₂_of_le (ξ m) (hξ m) le_rfl))
  rw [← h₁ m,← h₂ m]
  exact twoPoint_coupled Q (hf m) (hg m) (hm m)
    (fun _ hx => Set.mem_iInter₂.mp hx m le_rfl) K _ _ hδ

end FormalDP
end
