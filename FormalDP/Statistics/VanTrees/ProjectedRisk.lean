import FormalDP.Statistics.VanTrees.Functional
import FormalDP.Statistics.Scores.Conditional
import FormalDP.Statistics.Scores.ProjectedField

/-!
# van Trees after a measurable observation

For an observation of a dominated raw experiment, integration by parts can
be done on the raw space. Only the conditional score contributes to the
mixed moment, even when the observation has no smooth density available.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace NNReal ENNReal
namespace FormalDP
variable {p q : ℕ} {Y W Θ : Type*} [MeasurableSpace Y] [MeasurableSpace W]
    [MeasurableSpace Θ] {ν : Measure Y} [SFinite ν]

/-- Jointly measurable observed scores on a prescribed output kernel. The
identity of the conditional expectations holds separately at every parameter. -/
theorem exists_measurable_observedScore [MeasurableSpace.CountableOrCountablyGenerated Θ W]
    (K : Kernel Θ Y) [IsMarkovKernel K] (s : ∀ θ, Score (K θ) p)
    (hs : Measurable (fun z : Θ × Y => (s z.1).toFun z.2))
    {G : Y → W} (hG : Measurable G) (Q : Kernel Θ W) [IsMarkovKernel Q]
    (hQ : ∀ θ, (K θ).map G = Q θ) :
    ∃ t : ∀ θ, Score (Q θ) p, Measurable (fun z : Θ × W => (t z.1).toFun z.2) ∧
      ∀ θ, (t θ).toFun ∘ G =ᵐ[K θ] (K θ)[(s θ).toFun | MeasurableSpace.comap G inferInstance] := by
  obtain ⟨U, hU, he⟩ := exists_measurable_condExp_field (fun θ => K θ) K.measurable hG
    (fun θ => (s θ).toFun) hs (fun θ => (s θ).memLp.integrable (by norm_num))
  have hm (θ : Θ) : Measurable (fun w => U (θ, w)) := hU.comp measurable_prodMk_left
  have hl (θ : Θ) : MemLp (fun w => U (θ, w)) 2 (Q θ) := by
    rw [← hQ]
    exact (memLp_map_measure_iff (hm θ).aestronglyMeasurable hG.aemeasurable).mpr
      (((s θ).memLp.condExp (by norm_num)).ae_eq (he θ).symm)
  have hc (θ : Θ) : (∫ w, U (θ, w) ∂Q θ) = 0 := by
    rw [← hQ, integral_map hG.aemeasurable (hm θ).aestronglyMeasurable,
      integral_congr_ae (he θ), integral_condExp hG.comap_le]
    exact (s θ).centered
  exact ⟨fun θ => ⟨_, hl θ, hc θ⟩, hU, he⟩

private theorem score_pairing_of_observation {μ : Measure Y} [IsProbabilityMeasure μ]
    {G : Y → W} (hG : Measurable G) (s t : Score μ p)
    (ht : t.toFun =ᵐ[μ] μ[s.toFun | MeasurableSpace.comap G inferInstance])
    (c b : E p) (e : W → ℝ) (he : Measurable e) (h2 : MemLp (e ∘ G) 2 μ) :
    (∫ y, e (G y) * ⟪c + t.toFun y, b⟫ ∂μ) = ∫ y, e (G y) * ⟪c + s.toFun y, b⟫ ∂μ := by
  have hm := hG.comap_le
  have he' : @Measurable Y ℝ (MeasurableSpace.comap G inferInstance) _ (e ∘ G) :=
    he.comp (Measurable.of_comap_le le_rfl)
  have h := integral_condExp_pairing hm ((s.memLp.inner_const (𝕜 := ℝ) b)) h2
    he'.aestronglyMeasurable
  have htb : (fun y => ⟪t.toFun y, b⟫) =ᵐ[μ] μ[(fun y => ⟪s.toFun y, b⟫) | MeasurableSpace.comap G inferInstance] := by
    refine Filter.EventuallyEq.trans ?_ (conditionalScore_inner s hm b)
    filter_upwards [ht] with y hy
    exact congrArg (fun x => ⟪x, b⟫) hy
  simp only [inner_add_left, mul_add]
  erw [integral_add ((h2.integrable (by norm_num)).mul_const ⟪c, b⟫)
        (integrable_product_of_memLp_two h2 (t.memLp.inner_const (𝕜 := ℝ) b)),
      integral_add ((h2.integrable (by norm_num)).mul_const ⟪c, b⟫)
        (integrable_product_of_memLp_two h2 (s.memLp.inner_const (𝕜 := ℝ) b))]
  congr 1
  simp only [Function.comp_apply, mul_comm (e (G _))]
  refine Eq.trans ?_ h
  apply integral_congr_ae
  filter_upwards [htb] with y hy
  exact congrArg (fun x => x * e (G y)) hy

section Experiment

variable (K : Kernel (E p) Y) [IsMarkovKernel K] (ρ : E p → ℝ≥0)
    [IsProbabilityMeasure (volume.withDensity (fun θ => (ρ θ : ℝ≥0∞)))]
    (hc : ContDiff ℝ 1 (fun θ => (ρ θ : ℝ)))
    (hI : Integrable (fun θ => ‖gradient (fun t => (ρ t : ℝ)) θ‖^2 / (ρ θ : ℝ)) volume)
    (s : ∀ θ, Score (K θ) p)
    (hm : AEStronglyMeasurable (fun z : E p × Y => (s z.1).toFun z.2)
      ((volume.withDensity (fun θ => (ρ θ : ℝ≥0∞))) ⊗ₘ K))
    (htrace : Integrable (fun θ => Matrix.trace (operatorMatrix p (fisherInformation (s θ))))
      (volume.withDensity (fun θ => (ρ θ : ℝ≥0∞))))
    (f : E p → Y → ℝ≥0) (hf : Measurable (fun z : E p × Y => f z.1 z.2))
    (hl : ∀ θ, ν.withDensity (fun y => (f θ y : ℝ≥0∞)) = K θ)
    (hd : ∀ b, ∀ᵐ y ∂ν, ∀ θ ∈ tsupport ρ, HasLineDerivAt ℝ (fun x => (f x y : ℝ))
      ((f θ y : ℝ) * ⟪(s θ).toFun y, b⟫) θ b)
    (ψ : E p → E q) (hψ : ∀ θ ∈ tsupport ρ, DifferentiableAt ℝ ψ θ)
    (hD : Integrable (fderiv ℝ ψ) (volume.withDensity (fun θ => (ρ θ : ℝ≥0∞))))
    {G : Y → W} (hG : Measurable G) (Q : Kernel (E p) W)
    (hQ : ∀ θ, (K θ).map G = Q θ) (t : ∀ θ, Score (Q θ) p)
    (ht : Measurable (fun z : E p × W => (t z.1).toFun z.2))
    (hcond : ∀ θ, (t θ).toFun ∘ G =ᵐ[K θ]
      (K θ)[(s θ).toFun | MeasurableSpace.comap G inferInstance])
    (hti : Integrable (fun θ => Matrix.trace (operatorMatrix p (fisherInformation (t θ))))
      (volume.withDensity (fun θ => (ρ θ : ℝ≥0∞))))
    (T : W → E q) (hT : Measurable T)
local notation "πρ" => Measure.withDensity volume (fun θ => (ρ θ : ℝ≥0∞))
local notation "Jπ" => operatorMatrix p (fisherInformation (c1PriorScore ρ hc hI))
local notation "Dπ" => rectangularOperatorMatrix (∫ θ, fderiv ℝ ψ θ ∂πρ)

include hm htrace hf hl hd hψ hD hG hQ ht hcond hti hT

/-- B.1 for an estimator based on a measurable observation. Only raw
densities are differentiated. The information matrix uses observed scores. -/
theorem c1Prior_vanTrees_observation_matrix (hJ : (Jπ).PosDef)
    (he : MemLp (fun z : E p × Y => T (G z.2) - ψ z.1) 2 (πρ ⊗ₘ K)) :
    (operatorMatrix q (secondMoment (fun z : E p × Y => T (G z.2) - ψ z.1) he) -
      Dπ * (Jπ + averageFisherMatrix Q πρ t)⁻¹ * (Dπ).transpose).PosSemidef := by
  have hp (θ) : MeasurePreserving G (K θ) (Q θ) := ⟨hG, hQ θ⟩
  have hmean (θ) : (∫ y, ((t θ).toFun ∘ G) y ∂K θ) = 0 :=
    (integral_congr_ae (hcond θ)).trans ((integral_condExp hG.comap_le).trans (s θ).centered)
  let u (θ) : Score (K θ) p :=
    ⟨_, (t θ).memLp.comp_measurePreserving (hp θ), hmean θ⟩
  have hu (θ) : fisherInformation (u θ) = fisherInformation (t θ) := by
    rw [← secondMoment_score, ← secondMoment_score]
    exact secondMoment_comp_measurePreserving _ (t θ).memLp G (hp θ)
  have hum : Measurable (fun z : E p × Y => (u z.1).toFun z.2) :=
    ht.comp (measurable_fst.prodMk (hG.comp measurable_snd))
  have hi := experimentScore_memLp_of_integrable_trace (π := πρ) K u hum.aestronglyMeasurable
    (by simpa only [hu] using hti)
  have heq : averageFisherMatrix Q πρ t = averageFisherMatrix K πρ u := by
    ext i j
    simp only [averageFisherMatrix, hu]
  rw [heq]
  let Z := bayesScore K (c1PriorScore ρ hc hI) _ hi
    (Filter.Eventually.of_forall fun θ => (u θ).centered)
  refine functional_projection_lowerBound he Z _
    (hJ.add_posSemidef (averageFisherMatrix_posSemidef K u hi)) ?_
    (∫ θ, fderiv ℝ ψ θ ∂πρ) ?_
  · ext i j
    exact bayesScore_fisher_matrix K (c1PriorScore ρ hc hI) u hi i j
  intro a b
  refine Eq.trans ?_ (c1Prior_functional_mixedMoment K ρ hc hI s hm htrace f hf hl hd
    ψ hψ hD (T ∘ G) he a b)
  have hs := experimentScore_memLp_of_integrable_trace K s hm htrace
  let R := bayesScore K (c1PriorScore ρ hc hI) _ hs
    (Filter.Eventually.of_forall fun θ => (s θ).centered)
  have hae := he.inner_const (𝕜 := ℝ) a
  erw [Measure.integral_compProd (integrable_product_of_memLp_two hae
        (Z.memLp.inner_const (𝕜 := ℝ) b)),
      Measure.integral_compProd (integrable_product_of_memLp_two hae
        (R.memLp.inner_const (𝕜 := ℝ) b))]
  apply integral_congr_ae
  filter_upwards [(Measure.integrable_compProd_iff hae.integrable_sq.aestronglyMeasurable).mp
    hae.integrable_sq |>.1] with θ hθ
  have hem : Measurable (fun w => ⟪T w - ψ θ, a⟫) :=
    (hT.fun_sub measurable_const).inner measurable_const
  exact score_pairing_of_observation hG (s θ) (u θ) (hcond θ)
    ((c1PriorScore ρ hc hI).toFun θ) b _ hem
    ((memLp_two_iff_integrable_sq (hem.comp hG).aestronglyMeasurable).mpr hθ)

/-- Extended trace risk under the actual output law, including infinite risk. -/
theorem c1Prior_vanTrees_observation_trace
    (hJ : (Jπ).PosDef) (hψm : Measurable ψ) :
    ENNReal.ofReal (Matrix.trace
      (Dπ * (Jπ + averageFisherMatrix Q πρ t)⁻¹ * (Dπ).transpose)) ≤
      ∫⁻ θ, ∫⁻ y, ENNReal.ofReal (‖T y - ψ θ‖^2) ∂Q θ ∂πρ := by
  have hr (θ) : (∫⁻ w, ENNReal.ofReal (‖T w - ψ θ‖^2) ∂Q θ) =
      ∫⁻ y, ENNReal.ofReal (‖T (G y) - ψ θ‖^2) ∂K θ := by
    rw [← hQ, lintegral_map (((hT.fun_sub measurable_const).norm.pow_const _).ennreal_ofReal) hG]
  simp_rw [hr]
  let e : E p × Y → E q := fun z => T (G z.2) - ψ z.1
  have he : Measurable e := ((hT.comp hG).comp measurable_snd).sub (hψm.comp measurable_fst)
  have hloss : Measurable (fun z => ENNReal.ofReal (‖e z‖^2)) :=
    (he.norm.pow_const _).ennreal_ofReal
  rw [← Measure.lintegral_compProd hloss]
  by_cases hi : MemLp e 2 (πρ ⊗ₘ K)
  · have hb := (c1Prior_vanTrees_observation_matrix K ρ hc hI s hm htrace f hf hl hd
      ψ hψ hD hG Q hQ t ht hcond hti T hT hJ hi).trace_nonneg
    rw [Matrix.trace_sub, sub_nonneg, secondMoment_trace] at hb
    rw [← ofReal_integral_eq_lintegral_ofReal hi.norm.integrable_sq
      (Filter.Eventually.of_forall fun z => sq_nonneg ‖e z‖)]
    exact ENNReal.ofReal_le_ofReal hb
  · have hinf : (∫⁻ z, ENNReal.ofReal (‖e z‖^2) ∂(πρ ⊗ₘ K)) = ∞ := by
      by_contra hh
      apply hi
      exact (memLp_two_iff_integrable_sq_norm he.aestronglyMeasurable).mpr
        ((lintegral_ofReal_ne_top_iff_integrable (he.aestronglyMeasurable.norm.pow 2)
          (Filter.Eventually.of_forall fun z => sq_nonneg ‖e z‖)).mp hh)
    rw [hinf]
    exact le_top

end Experiment
end FormalDP
end
