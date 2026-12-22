import FormalDP.PrivateStatistics.AuxiliaryPrivacy
import FormalDP.Privacy.Composition
import FormalDP.Privacy.PrivacyLoss
import FormalDP.Statistics.Scores.Transport.RecordOperator

/-!
# Single-client information contraction

For `lem:single-client-zcdp-information`, compare each record and the release with
independent copies. Under the product law, the second moment of the score pairing
is bounded by the one-sample Fisher operator norm times the output Fisher trace.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
namespace FormalDP

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {P : Measure X} [IsProbabilityMeasure P] {p n : ℕ}

/-- Sample-level zCDP for a finite product of possibly different record spaces.
A replacement changes just the selected coordinate. -/
def IsProductZCDP {ι : Type*} [DecidableEq ι] {D : ι → Type*} [∀ i, MeasurableSpace (D i)]
    (K : Kernel ((i : ι) → D i) Y) (ρ : ℝ) : Prop :=
  ∀ (i : ι) (x : ∀ j, D j) (u v : D i), u ≠ v → ∀ a : RenyiOrder,
    renyiDivergence a (K (Function.update x i u)) (K (Function.update x i v)) ≤
      ((a : ℝ) * ρ : ℝ)

/-- The replacement form in Lemma A.2 is exactly Definition II.1
without auxiliary input. No comparison at an identical input is needed. -/
theorem isProductZCDP_iff_sample {D : Fin n → Type*} [∀ i, MeasurableSpace (D i)]
    {K : Kernel ((i : Fin n) → D i) Y} {ρ : ℝ} :
    IsProductZCDP K ρ ↔ IsSampleZCDP K ρ := by
  constructor
  · intro h x y hxy a
    obtain ⟨i,hi,he⟩ := hxy
    have hu : Function.update x i (y i) = y := by
      funext j
      by_cases hj : j = i
      · subst j
        simp
      rw [Function.update_of_ne hj, he j hj]
    simpa only [hu, Function.update_eq_self] using h i x (x i) (y i) hi a
  · intro h i x u v hne a
    exact h _ _ ⟨i, by simpa using hne, fun j hj => by simp only [Function.update_of_ne hj]⟩ a

/-- After fixing any auxiliary input the heterogeneous single-client
information theorem applies, even at histories of probability zero. -/
theorem IsAuxiliaryZCDP.product {D : Fin n → Type*} [∀ i, MeasurableSpace (D i)]
    {H : Type*} [MeasurableSpace H] {K : Kernel (((i : Fin n) → D i) × H) Y} {ρ : ℝ}
    (h : IsAuxiliaryZCDP K ρ) (r : H) :
    IsProductZCDP (D := D) (K.comap (fun d => (d,r)) (by fun_prop)) ρ :=
  isProductZCDP_iff_sample.mpr (h r)

theorem IsZCDP.toProductZCDP {M : Mechanism X Y n} {ρ : ℝ} (hM : IsZCDP M ρ) :
    IsProductZCDP (D := fun _ : Fin n => X) M.kernel ρ :=
  isProductZCDP_iff_sample.mpr ((isSampleZCDP_iff M).mpr hM)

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
  have hpair (x y : D i) : renyiDivergence renyiOrderTwo (K x) (K y) ≤ (2 * ρ : ℝ) := by
    refine averagedKernel_renyi_le (recordContextKernel M i) (Measure.pi ν) renyiOrderTwo
      (2 * ρ) ?_ x y
    intro u v S
    change renyiDivergence renyiOrderTwo (M (Function.update S i u))
      (M (Function.update S i v)) ≤ _
    by_cases huv : u = v
    · rw [huv, renyiDivergence_self]
      exact EReal.coe_nonneg.mpr (by positivity)
    · exact hM i S u v huv renyiOrderTwo
  rw [← independentRecord_mixture ν M i, ← Measure.compProd_const,
    Measure.compProd_eq_comp_prod, Measure.compProd_eq_comp_prod]
  apply renyiDivergence_mixture_le
  intro x
  rw [Kernel.prod_apply, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
    Measure.dirac_prod, Measure.dirac_prod]
  apply (renyiDivergence_map_le _ _ _ _ measurable_prodMk_left).trans
  have hm := renyiDivergence_mixture_le renyiOrderTwo (ν i) (Kernel.const (D i) (K x)) K
    (2 * ρ) (hpair x)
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

private theorem product_score_pairing_second {Q : Measure Y} [IsProbabilityMeasure Q]
    (s : Score P p) (U : Score Q p) :
    (∫ z : X × Y, ⟪s.toFun z.1, U.toFun z.2⟫ ^ 2 ∂P.prod Q) ≤
      ‖fisherInformation s‖ * Matrix.trace (operatorMatrix p (fisherInformation U)) := by
  rw [integral_prod_symm _ (product_score_pairing_memLp s U).integrable_sq,
    ← secondMoment_score U, secondMoment_trace, ← integral_const_mul]
  apply integral_mono_of_nonneg _ (U.memLp.norm.integrable_sq.const_mul _)
  · filter_upwards [] with y
    rw [← fisherInformation_quadratic]
    exact (real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left ((fisherInformation s).le_opNorm _) (norm_nonneg _)).trans_eq
        (by ring))
  · exact ae_of_all _ fun _ => integral_nonneg fun _ => sq_nonneg _

/-- The output Fisher trace is the sum of the record/output score pairings. -/
theorem singleClient_trace_pairing_sum (M : Mechanism X Y n) (s : Score P p) :
    let U := kernelScore (iidScore s n) M.kernel
    Matrix.trace (operatorMatrix p (fisherInformation U)) =
      ∑ i : Fin n, ∫ z : X × Y, ⟪s.toFun z.1, U.toFun z.2⟫
        ∂(P ⊗ₘ fixedRecordOutput M i (iidLaw P n)) := by
  intro U
  let e := EuclideanSpace.basisFun (Fin p) ℝ
  change (∑ j : Fin p, operatorMatrix p (fisherInformation U) j j) = _
  calc
    _ = ∑ j : Fin p, ∑ i : Fin n, ∫ z : X × Y, ⟪s.toFun z.1, e j⟫ * ⟪e j, U.toFun z.2⟫
          ∂(P ⊗ₘ fixedRecordOutput M i (iidLaw P n)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [operatorMatrix_apply, fisherInformation_quadratic,
        ← outputScore_pairing_sum M s (e j) (U.memLp.const_inner (𝕜 := ℝ) (e j))]
      apply integral_congr_ae
      filter_upwards [] with y
      change ⟪U.toFun y, e j⟫ ^ 2 = ⟪U.toFun y, e j⟫ * ⟪e j, U.toFun y⟫
      rw [real_inner_comm (e j), sq]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [← integral_finsetSum _ (fun j _ =>
        fixedRecord_pairing_integrable M s i (e j) (U.memLp.const_inner (𝕜 := ℝ) (e j)))]
      exact integral_congr_ae (ae_of_all _ fun z => e.sum_inner_mul_inner _ _)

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

/-- `lem:single-client-zcdp-information`. The bound holds also for zero budget,
zero records and singular one-sample Fisher information. -/
theorem singleClient_zcdp_information (M : Mechanism X Y n) (s : Score P p)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hM : IsZCDP M ρ) :
    Matrix.trace (operatorMatrix p (fisherInformation (kernelScore (iidScore s n) M.kernel))) ≤
      (Real.exp (2 * ρ) - 1) * (n : ℝ) ^ 2 * ‖fisherInformation s‖ := by
  let U := kernelScore (iidScore s n) M.kernel
  let t := Matrix.trace (operatorMatrix p (fisherInformation U))
  let κ := Real.exp (2 * ρ) - 1
  have ht : 0 ≤ t :=
    ((operatorMatrix_posSemidef_iff _).mpr (fisherInformation_positiveSemidefinite U)).trace_nonneg
  have hκ : 0 ≤ κ := sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity))
  change t ≤ κ * (n : ℝ) ^ 2 * ‖fisherInformation s‖
  have hg := product_score_pairing_memLp s U
  have hg0 : (∫ z : X × Y, ⟪s.toFun z.1, U.toFun z.2⟫ ∂P.prod (M.kernel ∘ₘ iidLaw P n)) = 0 := by
    rw [integral_prod_symm _ (hg.integrable (by norm_num))]
    simp [score_mean_inner]
  have hle : t ≤ n * (Real.sqrt κ * Real.sqrt (‖fisherInformation s‖ * t)) := by
    calc
      t = _ := singleClient_trace_pairing_sum M s
      _ ≤ ∑ _i : Fin n, Real.sqrt κ * Real.sqrt (‖fisherInformation s‖ * t) := by
        apply Finset.sum_le_sum
        intro i _
        exact (centered_pairing_le_of_renyi_two
          (singleClient_record_release_renyi M hρ hM P i) hg hg0).trans
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (product_score_pairing_second s U))
            (Real.sqrt_nonneg _))
      _ = _ := by simp [nsmul_eq_mul]
  rcases ht.eq_or_lt with he | hp
  · rw [← he]
    positivity
  have h2 := pow_le_pow_left₀ ht hle 2
  rw [mul_pow, mul_pow, Real.sq_sqrt hκ, Real.sq_sqrt (mul_nonneg (norm_nonneg _) ht)] at h2
  apply (mul_le_mul_iff_left₀ hp).mp
  nlinarith only [h2]

/-- Joint privacy and data-processing bound for one client. -/
theorem singleClient_zcdp_information_min (M : Mechanism X Y n) (s : Score P p)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hM : IsZCDP M ρ) :
    Matrix.trace (operatorMatrix p (fisherInformation (kernelScore (iidScore s n) M.kernel))) ≤
      min ((Real.exp (2 * ρ) - 1) * (n : ℝ) ^ 2 * ‖fisherInformation s‖)
        ((n : ℝ) * Matrix.trace (operatorMatrix p (fisherInformation s))) := by
  refine le_min (singleClient_zcdp_information M s hρ hM) ?_
  have h := ((loewnerLE_iff_matrix _ _).mp (iidKernelScore_fisher_le s n M.kernel)).trace_nonneg
  rwa [Matrix.trace_sub, sub_nonneg, map_smul, Matrix.trace_smul, smul_eq_mul] at h

end FormalDP
end
