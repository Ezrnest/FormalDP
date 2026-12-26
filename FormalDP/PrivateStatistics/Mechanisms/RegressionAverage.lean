import FormalDP.PrivateStatistics.Mechanisms.ClippedAverage
import FormalDP.Statistics.Models.HistogramFeatures

/-!
# Private averaging of orthogonal regression coefficients

A record consists of k independent private design and response pairs.
Compute all coefficients together, project to the signal ball and use
one Gaussian average over records. The noise is calibrated per record.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
open FeatureRegression
namespace RegressionAverage

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {p k n : ℕ} (V : OrthonormalFeatures μ p) (f : RegressionFunction μ)
    (σ : ℝ) {D R ρ : ℝ}

def statistic (z : X × E 1) := z.2 0 • V.v z.1

omit [IsProbabilityMeasure μ] in
theorem measurable_statistic : Measurable (statistic V) :=
  (show Measurable (fun z : X × E 1 => z.2 0) by fun_prop).smul (V.measurable.comp measurable_fst)

def contribution (z : X × E 1) := statistic V (observe f.eval z)

omit [IsProbabilityMeasure μ] in
theorem contribution_apply (z : X × E 1) (j : Fin p) :
    contribution V f z j = (f.eval z.1 + z.2 0) * V.v z.1 j := by
  simp [contribution,statistic,observe,response_apply]

theorem noise :
    MeanVariance (gaussianLocationLaw (0 : E 1) σ) (fun z => z 0) 0 (σ^2) := by
  rw [gaussianLocationLaw_eq_coordinateGaussian]
  exact coordinateGaussian_meanVariance _ _

theorem response_second :
    MemLp (fun z : X × E 1 => f.eval z.1 + z.2 0) 2 (input μ σ) ∧
      (∫ z, (f.eval z.1 + z.2 0)^2 ∂input μ σ) ≤ ‖f.toLp‖^2 + σ^2 := by
  have hf : MeanVariance μ f.eval (∫ x, f.eval x ∂μ) (Var[f.eval; μ]) := ⟨f.memLp,rfl,le_rfl⟩
  have h := hf.add_prod (noise σ)
  refine ⟨h.memLp,?_⟩
  have he : ‖f.toLp‖^2 = ∫ x, (f.eval x)^2 ∂μ := by
    rw [real_l2_norm_sq]
    exact integral_congr_ae (f.memLp.coeFn_toLp.mono fun _ h => congrArg (· ^ 2) h)
  have hh := h.biased_sq_error 0
  rw [variance_eq_sub f.memLp] at hh
  simp only [Pi.pow_apply,sub_zero,add_zero] at hh
  rw [he,input]
  linarith

variable (hV : ∀ x, ‖V.v x‖ ≤ D)
include hV

theorem contribution_mem (j : Fin p) : MemLp (fun z => contribution V f z j) 2 (input μ σ) := by
  have hm := (measurable_statistic V).comp (observe_measurable f.measurable)
  refine ((response_second f σ).1.norm.const_mul D).mono'
    (((show Measurable (fun z : E p => z j) by fun_prop).comp hm).aestronglyMeasurable)
    (ae_of_all _ fun z => ?_)
  rw [contribution_apply,norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right ((PiLp.norm_apply_le _ _).trans (hV _)) (norm_nonneg _)

theorem coordinate (j : Fin p) :
    MeanVariance (law μ σ f.eval) (fun z => statistic V z j) (V.coefficients f j)
      (∫ z, (contribution V f z j)^2 ∂input μ σ) := by
  have hi := contribution_mem V f σ hV j
  refine MeanVariance.map (T := observe f.eval) (μ := input μ σ) ?_ (observe_measurable f.measurable)
    ((show Measurable (fun z : E p => z j) by fun_prop).comp (measurable_statistic V))
  refine ⟨hi,?_,variance_le_expectation_sq hi.aestronglyMeasurable⟩
  change (∫ z, contribution V f z j ∂input μ σ) = _
  rw [input,integral_prod _ (hi.integrable (by norm_num)),V.coefficient]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  simp only [contribution_apply,integral_mul_const]
  rw [integral_add (integrable_const _) ((noise σ).memLp.integrable (by norm_num)),
    (noise σ).mean,integral_const,probReal_univ,one_smul,add_zero,mul_comm]

theorem total_second :
    (∑ j, ∫ z, (contribution V f z j)^2 ∂input μ σ) ≤ D^2 * (‖f.toLp‖^2 + σ^2) := by
  have hi (j : Fin p) := (contribution_mem V f σ hV j).integrable_sq
  rw [← integral_finsetSum _ (fun j _ => hi j)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (response_second f σ).2 (sq_nonneg _))
  rw [← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ fun j _ => hi j)
    ((response_second f σ).1.integrable_sq.const_mul _) (fun z => ?_)
  simp only [contribution_apply,mul_pow,← Finset.mul_sum,← EuclideanSpace.real_norm_sq_eq]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hV _) _)
    (sq_nonneg _)

theorem initial_error (hk : 0 < k) :
    (∫⁻ y, ENNReal.ofReal (‖empiricalAverage (statistic V) k y - V.coefficients f‖^2)
      ∂iidLaw (law μ σ f.eval) k) ≤ ENNReal.ofReal (D^2 * (‖f.toLp‖^2 + σ^2) / k) := by
  haveI : IsProbabilityMeasure (law μ σ f.eval) :=
    (Measure.isProbabilityMeasure_map_iff (observe_measurable f.measurable).aemeasurable).mpr inferInstance
  have hm (j : Fin p) : MeanVariance (iidLaw (law μ σ f.eval) k)
      (fun z => empiricalAverage (statistic V) k z j) (V.coefficients f j)
      ((∫ z, (contribution V f z j)^2 ∂input μ σ) / k) := by
    simpa only [iidLaw,empiricalAverage,PiLp.smul_apply,smul_eq_mul,WithLp.ofLp_sum,
      Finset.sum_apply] using (coordinate V f σ hV j).average hk
  refine le_trans (MeanVariance.vector_risk (T := empiricalAverage (statistic V) k)
    (θ := V.coefficients f) hm) (ENNReal.ofReal_le_ofReal ?_)
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right (total_second V f σ hV) (by positivity)

def release (R : ℝ) (k n : ℕ) (ρ : ℝ) :=
  ClippedAverage.release (empiricalAverage (statistic V) k)
    (empiricalAverage_measurable _ (measurable_statistic V) _) R n ρ

omit hV [IsProbabilityMeasure μ] in
theorem zcdp (hR : 0 ≤ R) (k n : ℕ) (hρ : 0 < ρ) :
    IsZCDP (release V R k n ρ) ρ :=
  ClippedAverage.zcdp _ _ hR _ hρ

/-- Error measured in the original function space. Both the design
points and their noisy responses belong to the same private record. -/
theorem error (hf : ‖f.toLp‖ ≤ R) (hk : 0 < k) (hn : 0 < n) (hρ : 0 < ρ) :
    (∫⁻ y, ENNReal.ofReal (‖V.synthesis y - f.toLp‖^2)
      ∂(iidLaw (iidLaw (law μ σ f.eval) k) n).bind (release V R k n ρ).kernel) ≤
      ENNReal.ofReal (D^2 * (R^2 + σ^2) / k + 2*p*R^2 / ((n:ℝ)^2 * ρ) +
        ‖V.synthesis (V.coefficients f) - f.toLp‖^2) := by
  haveI : IsProbabilityMeasure (law μ σ f.eval) :=
    (Measure.isProbabilityMeasure_map_iff (observe_measurable f.measurable).aemeasurable).mpr inferInstance
  let P := iidLaw (law μ σ f.eval) k
  let T := (iidLaw P n).bind (release V R k n ρ).kernel
  haveI : IsProbabilityMeasure P := by unfold P; infer_instance
  haveI : IsProbabilityMeasure T := by unfold T; infer_instance
  have hc := ClippedAverage.error (μ := P) (empiricalAverage (statistic V) k)
    (empiricalAverage_measurable _ (measurable_statistic V) k)
    ((V.coefficients_norm f).trans hf) hn hρ
  have hu := (initial_error V f σ hV hk).trans (ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add_left (pow_le_pow_left₀ (norm_nonneg _) hf 2) (σ^2)) (sq_nonneg _))
      (Nat.cast_nonneg k)))
  have he : (fun y => ENNReal.ofReal (‖V.synthesis y - f.toLp‖^2)) =
      (fun y => ENNReal.ofReal (‖y - V.coefficients f‖^2) +
        ENNReal.ofReal (‖V.synthesis (V.coefficients f) - f.toLp‖^2)) := by
    funext y
    rw [V.reconstruction_error,ENNReal.ofReal_add (by positivity) (by positivity)]
  rw [he,lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one,
    ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add_left (hc.trans (add_le_add_left hu _)) _

end RegressionAverage
end FormalDP
end
