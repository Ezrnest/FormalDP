import FormalDP.Privacy.RecordPrivacy
import FormalDP.Probability.IndependentRecords
import FormalDP.Privacy.RenyiComposition
import FormalDP.Privacy.PrivacyLoss
import FormalDP.Probability.RecordOutput
import FormalDP.Statistics.Scores.Independent
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

/-!
# Single-client record and output comparisons

The joint law of each record and the release is compared with the product of
their marginals. The score pairing and the conditional energy identities also
hold without a privacy assumption.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
namespace FormalDP

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {P : Measure X} [IsProbabilityMeasure P] {p n : ℕ}

/-- Order-two Rényi comparison of one record and the output with their
independent marginals, for arbitrary product laws. -/
theorem independentRecord_release_renyi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : ι → Type*} [∀ i, MeasurableSpace (D i)] (ν : (i : ι) → Measure (D i))
    [∀ i, IsProbabilityMeasure (ν i)] (M : Kernel ((i : ι) → D i) Y) [IsMarkovKernel M]
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hM : IsProductZCDP M ρ) (i : ι) :
    renyiDivergence renyiOrderTwo
      (ν i ⊗ₘ averagedKernel (recordContextKernel M i) (Measure.pi ν))
      ((ν i).prod (M ∘ₘ Measure.pi ν)) ≤ (2 * ρ : ℝ) := by
  let K := averagedKernel (recordContextKernel M i) (Measure.pi ν)
  rw [← independentRecord_mixture ν M i, ← Measure.compProd_const,
    Measure.compProd_eq_comp_prod, Measure.compProd_eq_comp_prod]
  apply renyiDivergence_mixture_le
  intro x
  rw [Kernel.prod_apply, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
    Measure.dirac_prod, Measure.dirac_prod]
  apply (renyiDivergence_map_le _ _ _ _ measurable_prodMk_left).trans
  have hm := renyiDivergence_mixture_le renyiOrderTwo (ν i) (Kernel.const (D i) (K x)) K
    (2 * ρ) (hM.averagedRecord_renyi hρ i (Measure.pi ν) renyiOrderTwo x)
  rwa [Measure.const_comp, measure_univ, one_smul] at hm

/-- A record and the release have order-two Rényi divergence at most `2ρ` from
the product of their marginals. Mixing the pairs with their first coordinate
attached works on arbitrary measurable output spaces. -/
theorem singleClient_record_release_renyi (M : Mechanism X Y n) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hM : IsZCDP M ρ) (P : Measure X) [IsProbabilityMeasure P] (i : Fin n) :
    renyiDivergence renyiOrderTwo (P ⊗ₘ fixedRecordOutput M i (iidLaw P n))
      (P.prod (M.kernel ∘ₘ iidLaw P n)) ≤ (2 * ρ : ℝ) := by
  exact independentRecord_release_renyi (fun _ : Fin n => P) M.kernel hρ hM.toProductZCDP i

theorem centered_pairing_le_of_renyi_two {Ω : Type*} [MeasurableSpace Ω]
    {R Q : Measure Ω} [IsProbabilityMeasure R] [IsProbabilityMeasure Q]
    {b : ℝ} (hd : renyiDivergence renyiOrderTwo R Q ≤ (b : EReal))
    {g : Ω → ℝ} (hg : MemLp g 2 Q) (hg0 : ∫ z, g z ∂Q = 0) :
    ∫ z, g z ∂R ≤ Real.sqrt (Real.exp b - 1) * Real.sqrt (∫ z, g z ^ 2 ∂Q) := by
  have hac := ((renyiDivergence_le_iff_ac_integral renyiOrderTwo R Q b).mp hd).1
  have hfin := ((renyiDivergence_le_iff_moment renyiOrderTwo R Q b).mp hd).trans_lt
    ENNReal.ofReal_lt_top
  have hL := likelihoodRatio_memLp_two R Q hac hfin.ne
  have hc : MemLp (fun z => likelihoodRatio R Q z - 1) 2 Q :=
    hL.sub (memLp_const (1 : ℝ))
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := Q) Real.HolderConjugate.two_two
    (f := fun z => |likelihoodRatio R Q z - 1|) (g := fun z => |g z|)
    (ae_of_all _ fun _ => abs_nonneg _) (ae_of_all _ fun _ => abs_nonneg _)
    (by simpa [Real.norm_eq_abs] using hc.norm) (by simpa [Real.norm_eq_abs] using hg.norm)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow, sq_abs] at hcs
  calc
    ∫ z, g z ∂R = ∫ z, (likelihoodRatio R Q z - 1) * g z ∂Q := by
      simp only [sub_mul, one_mul]
      rw [integral_sub (integrable_product_of_memLp_two hL hg) (hg.integrable (by norm_num)), hg0, sub_zero]
      exact (integral_toReal_rnDeriv_mul hac).symm
    _ ≤ ∫ z, |(likelihoodRatio R Q z - 1) * g z| ∂Q :=
      (le_abs_self _).trans abs_integral_le_integral_abs
    _ ≤ _ := by
      simp_rw [abs_mul]
      exact hcs.trans (mul_le_mul_of_nonneg_right
        (Real.sqrt_le_sqrt (chiSquare_le_of_renyi_two R Q hd)) (Real.sqrt_nonneg _))

omit [IsProbabilityMeasure P] in
theorem product_score_pairing_memLp {Q : Measure Y}
    (s : Score P p) (U : Score Q p) :
    MemLp (fun z : X × Y => ⟪s.toFun z.1, U.toFun z.2⟫) 2 (P.prod Q) := by
  have hm : AEStronglyMeasurable (fun z : X × Y => ⟪s.toFun z.1, U.toFun z.2⟫) (P.prod Q) :=
    s.memLp.aestronglyMeasurable.comp_fst.inner U.memLp.aestronglyMeasurable.comp_snd
  apply (memLp_two_iff_integrable_sq hm).mpr
  apply (s.memLp.norm.integrable_sq.mul_prod U.memLp.norm.integrable_sq).mono' (hm.pow 2)
  filter_upwards [] with z
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← mul_pow]
  exact sq_le_sq.mpr (by simpa using norm_inner_le_norm (𝕜 := ℝ) (s.toFun z.1) (U.toFun z.2))

/-- The output Fisher trace is the sum of the record/output score pairings. -/
theorem singleClient_trace_pairing_sum (M : Mechanism X Y n) (s : Score P p) :
    let U := kernelScore (iidScore s n) M.kernel
    Matrix.trace (operatorMatrix p (fisherInformation U)) =
      ∑ i : Fin n, ∫ z : X × Y, ⟪s.toFun z.1, U.toFun z.2⟫
        ∂(P ⊗ₘ fixedRecordOutput M i (iidLaw P n)) := by
  intro U
  rw [← secondMoment_score U, secondMoment_trace]
  simp_rw [← real_inner_self_eq_norm_sq]
  exact independentScore_pairing_sum (fun _ : Fin n => P) (fun _ => s) M.kernel U.memLp

/-- The energy identity in `lem:single-client-zcdp-information`. The conditioning
σ-algebra is generated by the actual release on the joint experiment. -/
theorem singleClient_conditional_energy (M : Mechanism X Y n) (s : Score P p) :
    let R := iidLaw P n ⊗ₘ M.kernel
    let m := MeasurableSpace.comap (Prod.snd : Dataset X n × Y → Y) inferInstance
    (∫ z, ‖(R[fun w => ∑ i, s.toFun (w.1 i) | m]) z‖ ^ 2 ∂R) =
      Matrix.trace (operatorMatrix p (fisherInformation (kernelScore (iidScore s n) M.kernel))) := by
  intro R
  dsimp only
  let U := kernelScore (iidScore s n) M.kernel
  have hout : R.map Prod.snd = M.kernel ∘ₘ iidLaw P n := Measure.snd_compProd _ _
  have hi := integral_map (μ := R) (f := fun y => ‖U.toFun y‖ ^ 2)
    measurable_snd.aemeasurable (by rw [hout]; exact U.memLp.norm.integrable_sq.aestronglyMeasurable)
  rw [hout] at hi
  rw [← secondMoment_score, secondMoment_trace, hi]
  apply integral_congr_ae
  filter_upwards [] with z
  exact congrArg (fun v : E p => ‖v‖ ^ 2) (congrFun (kernelScore_comp_snd (iidScore s n) M.kernel) z).symm

end FormalDP
end
