import FormalDP.Papers.PreciseEfficiency.Contraction.Transition.PrivacyGram
import FormalDP.LinearAlgebra.InverseLoss
import FormalDP.Statistics.Models.Categorical.Model
import FormalDP.Statistics.Experiments.Counts
import FormalDP.Statistics.DQM.Markov
import FormalDP.Statistics.Scores.Transport.InformationDecomposition

/-!
# Papers / PreciseEfficiency / Contraction / Transition / Information

Joint count scores control output information uniformly over compact parameter sets.
-/

section

/-! Total joint-score Gram asymptotics, with uniform parameter and mechanism quantifiers.
Manuscript: `eq:trans-total-joint-score-gram`. -/
noncomputable section
open Filter
open scoped Topology Matrix.Norms.Elementwise
namespace FormalDP
variable {d : ℕ} {Y : Type*} [MeasurableSpace Y]

/-- The actual total Gram has the sharp combined prior/privacy approximation whenever the
rescaled budgets are eventually bounded. The coefficient retains the actual budget at each n. -/
theorem countJointGram_uniform_bounded_budget
    (K : Set (CategoricalParameter d)) (hK : IsCompact K) (ρ : ℕ → ℝ)
    (hρ : Tendsto ρ atTop (𝓝[>] 0)) {L : ℝ} (hL : 0 < L)
    (hbudget : ∀ᶠ n : ℕ in atTop, (n + 1 : ℝ) * ρ n ≤ L) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      ∀ M : Mechanism (Option (Fin d)) Y (n + 1), IsZCDP M (ρ n) →
      ∀ q ∈ K, ∃ J ∈ categoricalGramRegion d,
        ‖(n + 1 : ℝ) • M.countJointGram q -
          (categoricalPrecision q.val + (2 * ((n + 1 : ℝ) * ρ n)) • J)‖ < ε := by
  intro ε hε
  obtain ⟨NP, hNP⟩ := countPriorGram_uniform_on_compact K hK (ε / 2) (by positivity)
  obtain ⟨NH, hNH⟩ := countPrivacyGram_uniform_approximation (Y := Y) K hK ρ hρ
    (ε / (4 * L)) (by positivity)
  have hp : ∀ᶠ n in atTop, 0 < ρ n := hρ.eventually self_mem_nhdsWithin
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop NP, eventually_ge_atTop NH, hp, hbudget]
    with n hnP hnH hp hb
  intro M hM q hq
  obtain ⟨J, hJ, hH⟩ := hNH n hnH M hM q hq
  have hP := hNP (n + 1) (by omega) q hq
  simp only [Nat.cast_add, Nat.cast_one] at hP
  refine ⟨J, hJ, ?_⟩
  have hscale : (2 * ((n + 1 : ℝ) * ρ n)) * (2 * ρ n)⁻¹ = (n + 1 : ℝ) := by
    have hp0 := hp.ne'
    field_simp
  have he : (n + 1 : ℝ) • M.countJointGram q -
      (categoricalPrecision q.val + (2 * ((n + 1 : ℝ) * ρ n)) • J) =
      ((n + 1 : ℝ) • countPriorGram q (n + 1) - categoricalPrecision q.val) +
      (2 * ((n + 1 : ℝ) * ρ n)) • ((2 * ρ n)⁻¹ • M.countPrivacyGram q - J) := by
    rw [M.countJointGram_split hM q, smul_add, smul_sub, smul_smul, hscale]
    abel
  rw [he]
  have hb0 : 0 ≤ 2 * ((n + 1 : ℝ) * ρ n) := by positivity
  have ht := norm_add_le ((n + 1 : ℝ) • countPriorGram q (n + 1) - categoricalPrecision q.val)
    ((2 * ((n + 1 : ℝ) * ρ n)) • ((2 * ρ n)⁻¹ • M.countPrivacyGram q - J))
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hb0] at ht
  have hbound := mul_le_mul_of_nonneg_right (show 2 * ((n + 1 : ℝ) * ρ n) ≤ 2 * L by linarith)
    (norm_nonneg ((2 * ρ n)⁻¹ • M.countPrivacyGram q - J))
  have hsmall := mul_lt_mul_of_pos_left hH (show 0 < 2 * L by positivity)
  have hc : 2 * L * (ε / (4 * L)) = ε / 2 := by field_simp; norm_num
  rw [hc] at hsmall
  nlinarith

/-- Convergent transition budgets give the manuscript's total Gram asymptotic formula,
uniformly over all private mechanisms and the fixed compact interior. -/
theorem countJointGram_uniform_on_compact
    (K : Set (CategoricalParameter d)) (hK : IsCompact K) (ρ : ℕ → ℝ)
    (hρ : Tendsto ρ atTop (𝓝[>] 0)) {lam : ℝ}
    (hlam : Tendsto (fun n : ℕ => (n + 1 : ℝ) * ρ n) atTop (𝓝 lam)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      ∀ M : Mechanism (Option (Fin d)) Y (n + 1), IsZCDP M (ρ n) →
      ∀ q ∈ K, ∃ J ∈ categoricalGramRegion d,
        ‖(n + 1 : ℝ) • M.countJointGram q -
          (categoricalPrecision q.val + (2 * ((n + 1 : ℝ) * ρ n)) • J)‖ < ε := by
  have hb : ∀ᶠ n : ℕ in atTop, (n + 1 : ℝ) * ρ n ≤ |lam| + 1 :=
    (hlam.eventually (eventually_lt_nhds (show lam < |lam| + 1 by linarith [le_abs_self lam]))).mono
      (fun _ h => h.le)
  exact countJointGram_uniform_bounded_budget K hK ρ hρ (by positivity) hb

/-- Total-sample indexing of the sharp Gram formula, exactly as in the manuscript.
The threshold is independent of the private mechanism and of the point in the compact set. -/
theorem countJointGram_uniform_sample_size
    (K : Set (CategoricalParameter d)) (hK : IsCompact K) (ρ : ℕ → ℝ)
    (hρ : Tendsto ρ atTop (𝓝[>] 0)) {lam : ℝ}
    (hlam : Tendsto (fun n : ℕ => (n : ℝ) * ρ n) atTop (𝓝 lam)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      ∀ M : Mechanism (Option (Fin d)) Y n, IsZCDP M (ρ n) →
      ∀ q ∈ K, ∃ J ∈ categoricalGramRegion d,
        ‖(n : ℝ) • M.countJointGram q -
          (categoricalPrecision q.val + (2 * ((n : ℝ) * ρ n)) • J)‖ < ε := by
  intro ε hε
  have hr := hρ.comp (tendsto_add_atTop_nat 1)
  have hl : Tendsto (fun m : ℕ => (m + 1 : ℝ) * ρ (m + 1)) atTop (𝓝 lam) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      hlam.comp (tendsto_add_atTop_nat 1)
  obtain ⟨N, hN⟩ := countJointGram_uniform_on_compact (Y := Y) K hK
    (fun m => ρ (m + 1)) hr hl ε hε
  refine ⟨N + 1, ?_⟩
  intro n hn M hM q hq
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  simpa only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one] using
    hN m (by omega) M hM q hq

/-- The actual cross moment and total Gram admit simultaneous uniform approximations.
The same feasible matrix witnesses the Gram approximation at the original sample size. -/
theorem countJointMoments_uniform_on_compact
    (K : Set (CategoricalParameter d)) (hK : IsCompact K) (ρ : ℕ → ℝ)
    (hρ : Tendsto ρ atTop (𝓝[>] 0)) {lam : ℝ}
    (hlam : Tendsto (fun n : ℕ => (n : ℝ) * ρ n) atTop (𝓝 lam)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      ∀ M : Mechanism (Option (Fin d)) Y n, IsZCDP M (ρ n) →
      ∀ q ∈ K, ∃ J ∈ categoricalGramRegion d,
        ‖M.countCrossMatrix q - 1‖ < ε ∧
        ‖(n : ℝ) • M.countJointGram q -
          (categoricalPrecision q.val + (2 * ((n : ℝ) * ρ n)) • J)‖ < ε := by
  intro ε hε
  obtain ⟨NG, hNG⟩ := countJointGram_uniform_sample_size (Y := Y) K hK ρ hρ hlam ε hε
  obtain ⟨NC, hNC⟩ := countCrossMatrix_norm_uniform_on_compact (Y := Y) K hK ε hε
  refine ⟨max NG NC, ?_⟩
  intro n hn M hM q hq
  obtain ⟨J, hJ, hG⟩ := hNG n (le_trans (le_max_left _ _) hn) M hM q hq
  exact ⟨J, hJ, hNC n (le_trans (le_max_right _ _) hn) M (ρ n) hM q hq, hG⟩

/-- The transition target matrices form a compact set of positive-definite matrices.
Zero budgets and dimension zero are included. -/
theorem categoricalTransition_compact_posDef
    (K : Set (CategoricalParameter d)) (hK : IsCompact K) (L : ℝ) :
    IsCompact ((fun z : CategoricalParameter d × ℝ × Matrix (Fin d) (Fin d) ℝ =>
      categoricalPrecision z.1.val + (2 * z.2.1) • z.2.2) ''
      (K ×ˢ Set.Icc 0 L ×ˢ categoricalGramRegion d)) ∧
    ∀ A ∈ ((fun z : CategoricalParameter d × ℝ × Matrix (Fin d) (Fin d) ℝ =>
      categoricalPrecision z.1.val + (2 * z.2.1) • z.2.2) ''
      (K ×ˢ Set.Icc 0 L ×ˢ categoricalGramRegion d)), A.PosDef := by
  constructor
  · apply (hK.prod (isCompact_Icc.prod (categoricalGramRegion_isCompact d))).image
    exact (categoricalPrecision_continuous.comp continuous_fst).add
      ((continuous_const.mul (continuous_fst.comp continuous_snd)).smul
        (continuous_snd.comp continuous_snd))
  · rintro A ⟨⟨q, t, J⟩, h, rfl⟩
    exact (categoricalPrecision_posDef q.val q.property.1 q.property.2).add_posSemidef
      (h.2.2.1.smul (mul_nonneg (by norm_num) h.2.1.1))

/-- The inverse of the normalized actual Gram approaches the inverse transition target,
uniformly over compact interiors and all private mechanisms. -/
theorem countJointGram_inverse_uniform_on_compact
    (K : Set (CategoricalParameter d)) (hK : IsCompact K) (ρ : ℕ → ℝ)
    (hρ : Tendsto ρ atTop (𝓝[>] 0)) {lam : ℝ}
    (hlam : Tendsto (fun n : ℕ => (n : ℝ) * ρ n) atTop (𝓝 lam)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      ∀ M : Mechanism (Option (Fin d)) Y n, IsZCDP M (ρ n) →
      ∀ q ∈ K, ∃ J ∈ categoricalGramRegion d,
        IsUnit (M.countJointGram q) ∧
        ‖M.countCrossMatrix q - 1‖ < ε ∧
        ‖(n : ℝ)⁻¹ • (M.countJointGram q)⁻¹ -
          (categoricalPrecision q.val + (2 * ((n : ℝ) * ρ n)) • J)⁻¹‖ < ε := by
  intro ε hε
  obtain ⟨hcompact, hpos⟩ := categoricalTransition_compact_posDef K hK (|lam| + 1)
  obtain ⟨δ, hδ, hd⟩ := compact_posDef_inverse_stability _ hcompact hpos hε
  obtain ⟨N, hN⟩ := countJointMoments_uniform_on_compact (Y := Y) K hK ρ hρ hlam
    (min δ ε) (lt_min hδ hε)
  have hb : ∀ᶠ n : ℕ in atTop, (n : ℝ) * ρ n ≤ |lam| + 1 :=
    (hlam.eventually (eventually_lt_nhds (show lam < |lam| + 1 by linarith [le_abs_self lam]))).mono
      (fun _ h => h.le)
  have hp : ∀ᶠ n in atTop, 0 < ρ n := hρ.eventually self_mem_nhdsWithin
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1, hp, hb] with n hn hn1 hp hb
  intro M hM q hq
  obtain ⟨J, hJ, hC, hG⟩ := hN n hn M hM q hq
  obtain ⟨hunit, hinv⟩ := hd _
    ⟨(q, (n : ℝ) * ρ n, J), ⟨hq, ⟨⟨by positivity, hb⟩, hJ⟩⟩, rfl⟩
    _ (lt_of_lt_of_le hG (min_le_left _ _))
  have hdet := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  rw [Matrix.det_smul] at hdet
  have hGu : IsUnit (M.countJointGram q) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (mul_ne_zero_iff.mp hdet).2)
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  letI : Invertible (n : ℝ) := invertibleOfNonzero hn0
  rw [Matrix.inv_smul (A := M.countJointGram q) (n : ℝ) ((Matrix.isUnit_iff_isUnit_det _).mp hGu), invOf_eq_inv] at hinv
  exact ⟨J, hJ, hGu, lt_of_lt_of_le hC (min_le_right _ _), hinv⟩

/-- The manuscript's residual covariance target on the actual count/output experiment.
All L², cross-moment, invertibility and uniform perturbation conditions are proved internally. -/
theorem countResidualGram_uniform_lowerBound
    (K : Set (CategoricalParameter d)) (hK : IsCompact K) (ρ : ℕ → ℝ)
    (hρ : Tendsto ρ atTop (𝓝[>] 0)) {lam : ℝ}
    (hlam : Tendsto (fun n : ℕ => (n : ℝ) * ρ n) atTop (𝓝 lam)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      ∀ M : Mechanism (Option (Fin d)) Y n, IsZCDP M (ρ n) →
      ∀ q ∈ K, ∃ J ∈ categoricalGramRegion d,
        ((n : ℝ)⁻¹ • M.countResidualGram q -
          (categoricalPrecision q.val + (2 * ((n : ℝ) * ρ n)) • J)⁻¹ + ε • 1).PosSemidef := by
  intro ε hε
  obtain ⟨hc, hp⟩ := categoricalTransition_compact_posDef K hK (|lam| + 1)
  have hi := hc.image_of_continuousOn (fun A hA =>
    (posDef_inverse_continuousAt (hp A hA)).continuousWithinAt)
  obtain ⟨δ, hδ, hd⟩ := compact_matrix_conjugation_stability _ hi hε
  obtain ⟨N, hN⟩ := countJointGram_inverse_uniform_on_compact (Y := Y) K hK ρ hρ hlam δ hδ
  have hb : ∀ᶠ n : ℕ in atTop, (n : ℝ) * ρ n ≤ |lam| + 1 :=
    (hlam.eventually (eventually_lt_nhds (show lam < |lam| + 1 by linarith [le_abs_self lam]))).mono
      (fun _ h => h.le)
  have hρp : ∀ᶠ n in atTop, 0 < ρ n := hρ.eventually self_mem_nhdsWithin
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop N, hρp, hb] with n hn hρp hb
  intro M hM q hq
  obtain ⟨J, hJ, hGu, hC, hG⟩ := hN n hn M hM q hq
  let A := categoricalPrecision q.val + (2 * ((n : ℝ) * ρ n)) • J
  let C := M.countCrossMatrix q
  let B := (n : ℝ)⁻¹ • (M.countJointGram q)⁻¹
  have hsmall : ‖(operatorMatrix d).symm (C * B * C.transpose - A⁻¹)‖ < ε := by
    apply hd _ ?_ C B hC hG
    exact ⟨A, ⟨(q, (n : ℝ) * ρ n, J), ⟨hq, ⟨⟨by positivity, hb⟩, hJ⟩⟩, rfl⟩, rfl⟩
  have hA : A.PosDef :=
    (categoricalPrecision_posDef q.val q.property.1 q.property.2).add_posSemidef
      (hJ.1.smul (by positivity))
  have hB : B.PosSemidef := (M.countJointGram_posSemidef hM q).inv.smul (by positivity)
  have hP : (C * B * C.transpose).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hB.mul_mul_conjTranspose_same C
  have herr := matrix_perturbation_add_identity (hP.isHermitian.sub hA.inv.isHermitian) hsmall.le
  have hproj := (M.countResidualGram_projection hM q hGu).smul
    (show 0 ≤ (n : ℝ)⁻¹ by positivity)
  have hsum := hproj.add herr
  refine ⟨J, hJ, ?_⟩
  convert! hsum using 1
  dsimp only [A, B, C]
  rw [smul_sub, Matrix.mul_smul, Matrix.smul_mul]
  abel

end FormalDP
end

end

section

/-! Actual count residuals and canonical-score output information on a finite alphabet.
Includes the actual DQM output model for `lem:trans-count-residual-info`. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace FormalDP
variable {d n : ℕ} {Y : Type*} [MeasurableSpace Y]

/-- Conditional residual of centered counts under the actual iid input/output law. -/
def categoricalCountResidual (q : CategoricalParameter d)
    (K : Kernel (Dataset (Option (Fin d)) n) Y) [IsMarkovKernel K]
    (z : Dataset (Option (Fin d)) n × Y) : E d :=
  (iidLaw (categoricalLaw q) n ⊗ₘ K)[(fun w => categoricalCountVector w.1 - (n : ℝ) • q.val) |
      (inferInstance : MeasurableSpace Y).comap Prod.snd] z -
    (categoricalCountVector z.1 - (n : ℝ) • q.val)

/-- All second moments of the actual conditional count residual exist. -/
theorem categoricalCountResidual_memLp (q : CategoricalParameter d)
    (K : Kernel (Dataset (Option (Fin d)) n) Y) [IsMarkovKernel K] :
    MemLp (categoricalCountResidual q K) 2 (iidLaw (categoricalLaw q) n ⊗ₘ K) := by
  have hf := (categoricalCountVector_memLp q n).comp_measurePreserving
    (show MeasurePreserving Prod.fst (iidLaw (categoricalLaw q) n ⊗ₘ K)
      (iidLaw (categoricalLaw q) n) from ⟨measurable_fst, Measure.fst_compProd _ _⟩)
  exact (hf.condExp (by norm_num)).sub hf

/-- Subtracting nq before conditioning does not change the manuscript's residual E[M|Z]-M. -/
theorem categoricalCountResidual_eq_raw (q : CategoricalParameter d)
    (K : Kernel (Dataset (Option (Fin d)) n) Y) [IsMarkovKernel K] :
    categoricalCountResidual q K =ᵐ[iidLaw (categoricalLaw q) n ⊗ₘ K]
      (fun z => (iidLaw (categoricalLaw q) n ⊗ₘ K)[(fun w => categoricalCountVector w.1) |
        (inferInstance : MeasurableSpace Y).comap Prod.snd] z - categoricalCountVector z.1) := by
  have hf := (categoricalCountVector_memLp q n).comp_measurePreserving
    (show MeasurePreserving Prod.fst (iidLaw (categoricalLaw q) n ⊗ₘ K)
      (iidLaw (categoricalLaw q) n) from ⟨measurable_fst, Measure.fst_compProd _ _⟩)
  have hraw : MemLp (fun z : Dataset (Option (Fin d)) n × Y => categoricalCountVector z.1)
      2 (iidLaw (categoricalLaw q) n ⊗ₘ K) := by
    convert! hf.add (memLp_const ((n : ℝ) • q.val)) using 1
    funext z
    simp
  have he := condExp_sub (hraw.integrable (by norm_num)) (integrable_const ((n : ℝ) • q.val))
    ((inferInstance : MeasurableSpace Y).comap Prod.snd)
  rw [condExp_const measurable_snd.comap_le] at he
  filter_upwards [he] with z hz
  change (iidLaw (categoricalLaw q) n ⊗ₘ K)[(fun w => categoricalCountVector w.1 - (n : ℝ) • q.val) |
      (inferInstance : MeasurableSpace Y).comap Prod.snd] z =
    (iidLaw (categoricalLaw q) n ⊗ₘ K)[(fun w => categoricalCountVector w.1) |
      (inferInstance : MeasurableSpace Y).comap Prod.snd] z - (n : ℝ) • q.val at hz
  dsimp only [categoricalCountResidual]
  rw [hz]
  abel

/-- The exact output information identity for the actual canonical categorical sum-score.
There is no covariance or score-representation assumption: both were proved from the law. -/
theorem categoricalOutput_information_residual (q : CategoricalParameter d)
    (K : Kernel (Dataset (Option (Fin d)) n) Y) [IsMarkovKernel K] :
    operatorMatrix d (fisherInformation (kernelScore (iidScore (categoricalProbabilityScore q) n) K)) =
      (n : ℝ) • categoricalPrecision q.val -
        categoricalPrecision q.val *
          operatorMatrix d (secondMoment (categoricalCountResidual q K)
            (categoricalCountResidual_memLp q K)) * categoricalPrecision q.val := by
  let B := (operatorMatrix d).symm (categoricalPrecision q.val)
  let f := fun S : Dataset (Option (Fin d)) n => categoricalCountVector S - (n : ℝ) • q.val
  have hf : MemLp f 2 (iidLaw (categoricalLaw q) n) := categoricalCountVector_memLp q n
  have hs : (iidScore (categoricalProbabilityScore q) n).toFun =ᵐ[iidLaw (categoricalLaw q) n]
      (fun S => B (f S)) := Filter.Eventually.of_forall (categoricalSumScore_linear q)
  have ht := secondMoment_congr_ae (iidScore (categoricalProbabilityScore q) n).memLp
    (hf.continuousLinearMap_comp B) hs
  rw [secondMoment_score, iidScore_fisher, secondMoment_linearMap f hf B] at ht
  have ho := kernelScore_fisher_linearResidual (iidScore (categoricalProbabilityScore q) n)
    K f hf B hs
  change fisherInformation (kernelScore (iidScore (categoricalProbabilityScore q) n) K) =
    B.comp ((secondMoment f hf).comp B.adjoint) -
      B.comp ((secondMoment (categoricalCountResidual q K)
        (categoricalCountResidual_memLp q K)).comp B.adjoint) at ho
  rw [← ht] at ho
  have hm := congrArg (operatorMatrix d) ho
  have hsym : (categoricalPrecision q.val).transpose = categoricalPrecision q.val :=
    (categoricalPrecision_posDef q.val q.property.1 q.property.2).isHermitian.eq
  simpa only [map_sub, map_smul, categoricalProbabilityScore_fisher,
    operatorMatrix_comp, operatorMatrix_adjoint, B, (operatorMatrix d).apply_symm_apply,
    hsym, Matrix.mul_assoc] using hm

/-- Exact n-normalization of the canonical-output count residual identity, for n>0. -/
theorem categoricalOutput_information_residual_normalized (q : CategoricalParameter d)
    (K : Kernel (Dataset (Option (Fin d)) n) Y) [IsMarkovKernel K] (hn : 0 < n) :
    (n : ℝ)⁻¹ • operatorMatrix d
      (fisherInformation (kernelScore (iidScore (categoricalProbabilityScore q) n) K)) =
      categoricalPrecision q.val - categoricalPrecision q.val *
        ((n : ℝ)⁻¹ • operatorMatrix d (secondMoment (categoricalCountResidual q K)
          (categoricalCountResidual_memLp q K))) * categoricalPrecision q.val := by
  rw [categoricalOutput_information_residual, smul_sub, smul_smul,
    inv_mul_cancel₀ (by exact_mod_cast hn.ne'), one_smul]
  simp only [Matrix.mul_smul, Matrix.smul_mul]

/-- One actual output DQM model satisfies the count residual information identity at every
interior parameter. This proves `lem:trans-count-residual-info`; the unnormalized identity
also covers zero samples, and the normalized identity requires positive sample size. -/
theorem exists_categoricalDQMOutput_residual
    (K : Kernel (Dataset (Option (Fin d)) n) Y) [IsMarkovKernel K]
    (q₀ : CategoricalParameter d) :
    ∃ N : DQMDensityModel
        (((iidLaw (Measure.count : Measure (Option (Fin d))) n).toFinite ⊗ₘ K).map Prod.snd)
        (openCategoricalSimplex d),
      (∀ q : CategoricalParameter d,
        (((iidLaw (Measure.count : Measure (Option (Fin d))) n).toFinite ⊗ₘ K).map Prod.snd).withDensity
          (fun y => (N.density q.val y : ENNReal)) = K ∘ₘ iidLaw (categoricalLaw q) n) ∧
      (∀ q : CategoricalParameter d,
        operatorMatrix d (fisherInformation (N.score q)) =
          (n : ℝ) • categoricalPrecision q.val - categoricalPrecision q.val *
            operatorMatrix d (secondMoment (categoricalCountResidual q K)
              (categoricalCountResidual_memLp q K)) * categoricalPrecision q.val) ∧
      (∀ q : CategoricalParameter d, 0 < n →
        (n : ℝ)⁻¹ • operatorMatrix d (fisherInformation (N.score q)) =
          categoricalPrecision q.val - categoricalPrecision q.val *
            ((n : ℝ)⁻¹ • operatorMatrix d (secondMoment (categoricalCountResidual q K)
              (categoricalCountResidual_memLp q K))) * categoricalPrecision q.val) := by
  obtain ⟨N, hl, hf⟩ := (categoricalDQM d).exists_iidKernelOutput_fisher K q₀
  refine ⟨N, hl, ?_, ?_⟩
  · intro q
    rw [hf q]
    exact categoricalOutput_information_residual q K
  · intro q hn
    rw [hf q]
    exact categoricalOutput_information_residual_normalized q K hn

/-- The actual conditional count residual has the manuscript's coordinate bound |R_i|≤n. -/
theorem categoricalCountResidual_abs_le (q : CategoricalParameter d)
    (K : Kernel (Dataset (Option (Fin d)) n) Y) [IsMarkovKernel K] (i : Fin d) :
    ∀ᵐ z ∂(iidLaw (categoricalLaw q) n ⊗ₘ K), |categoricalCountResidual q K z i| ≤ (n : ℝ) := by
  let f := fun z : Dataset (Option (Fin d)) n × Y => categoricalCountVector z.1
  have hf : Integrable f (iidLaw (categoricalLaw q) n ⊗ₘ K) := by
    have hm := (categoricalCountVector_memLp q n).comp_measurePreserving
      (show MeasurePreserving Prod.fst (iidLaw (categoricalLaw q) n ⊗ₘ K)
        (iidLaw (categoricalLaw q) n) from ⟨measurable_fst, Measure.fst_compProd _ _⟩)
    convert (hm.add (memLp_const ((n : ℝ) • q.val))).integrable (by norm_num) using 1
    funext z
    simp [f]
  let e := PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin d => ℝ) i
  have he := e.comp_condExp_comm (m := (inferInstance : MeasurableSpace Y).comap Prod.snd) hf
  have hb := conditionalResidual_abs_le measurable_snd.comap_le (e.integrable_comp hf)
    (C := (n : ℝ))
    (Filter.Eventually.of_forall (fun z => by
      change 0 ≤ (datasetCounts z.1 (some i) : ℝ)
      positivity))
    (Filter.Eventually.of_forall (fun z => by
      change (datasetCounts z.1 (some i) : ℝ) ≤ (n : ℝ)
      exact_mod_cast datasetCounts_le z.1 (some i)))
  filter_upwards [categoricalCountResidual_eq_raw q K, he, hb] with z hz hez hbz
  rw [hz]
  change |e ((iidLaw (categoricalLaw q) n ⊗ₘ K)[f |
      (inferInstance : MeasurableSpace Y).comap Prod.snd] z) - e (f z)| ≤ (n : ℝ)
  change e ((iidLaw (categoricalLaw q) n ⊗ₘ K)[f |
      (inferInstance : MeasurableSpace Y).comap Prod.snd] z) = _ at hez
  rw [hez]
  exact hbz

/-- Exact geometric control of a count-residual boundary integral, uniformly over all kernels. -/
theorem categoricalCountResidual_boundary_le (q : CategoricalParameter d)
    (K : Kernel (Dataset (Option (Fin d)) n) Y) [IsMarkovKernel K]
    (i : Fin d) (a : Option (Fin d)) :
    |∫ z in {z | datasetCounts z.1 a = 0}, categoricalCountResidual q K z i
      ∂(iidLaw (categoricalLaw q) n ⊗ₘ K)| ≤
      (n : ℝ) * (1 - categoricalWeight q.val a) ^ n := by
  have hp : MeasurePreserving Prod.fst (iidLaw (categoricalLaw q) n ⊗ₘ K)
      (iidLaw (categoricalLaw q) n) := ⟨measurable_fst, Measure.fst_compProd _ _⟩
  have hj := hp.measure_preimage
    (show MeasurableSet {S : Dataset (Option (Fin d)) n | datasetCounts S a = 0} from
      Set.to_countable _ |>.measurableSet).nullMeasurableSet
  change (iidLaw (categoricalLaw q) n ⊗ₘ K) {z | datasetCounts z.1 a = 0} =
    iidLaw (categoricalLaw q) n {S | datasetCounts S a = 0} at hj
  have hb := norm_integral_le_of_norm_le_const
    (μ := (iidLaw (categoricalLaw q) n ⊗ₘ K).restrict {z | datasetCounts z.1 a = 0})
    (f := fun z => categoricalCountResidual q K z i)
    ((ae_restrict_of_ae (categoricalCountResidual_abs_le q K i)).mono (fun z hz => by
      simpa only [Real.norm_eq_abs] using hz))
  simpa only [Real.norm_eq_abs, measureReal_def, Measure.restrict_apply_univ,
    hj, categoricalLaw_count_zero_real] using hb

/-- A common interior margin bounds all these boundary integrals without any mechanism constant. -/
theorem categoricalCountResidual_boundary_le_margin (q : CategoricalParameter d)
    (K : Kernel (Dataset (Option (Fin d)) n) Y) [IsMarkovKernel K]
    (i : Fin d) (a : Option (Fin d)) {η : ℝ} (hη : η ≤ categoricalWeight q.val a) :
    |∫ z in {z | datasetCounts z.1 a = 0}, categoricalCountResidual q K z i
      ∂(iidLaw (categoricalLaw q) n ⊗ₘ K)| ≤ (n : ℝ) * (1 - η) ^ n := by
  apply (categoricalCountResidual_boundary_le q K i a).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
  exact pow_le_pow_left₀ (sub_nonneg.mpr (categoricalWeight_le_one q a)) (by linarith) n

end FormalDP
end

end

section

/-! Transfer of actual count-residual covariance to finite-alphabet output information.
Manuscript: `eq:trans-count-residual-info`, `thm:trans-categorical-contraction`. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology RealInnerProductSpace Matrix.Norms.Elementwise
namespace FormalDP
variable {d n : ℕ} {Y : Type*} [MeasurableSpace Y]

/-- The globally chosen residual version agrees with the vector conditional residual. -/
theorem Mechanism.countResidualVector_eq_condExp (M : Mechanism (Option (Fin d)) Y n)
    (q : CategoricalParameter d) :
    M.countResidualVector q =ᵐ[iidCountLaw (categoricalLaw q) n ⊗ₘ M.countChannel]
      (fun z => (iidCountLaw (categoricalLaw q) n ⊗ₘ M.countChannel)[
        (fun w => WithLp.toLp 2 (fun i : Fin d => (w.1.val (some i) : ℝ))) |
        (inferInstance : MeasurableSpace Y).comap Prod.snd] z -
        WithLp.toLp 2 (fun i => (z.1.val (some i) : ℝ))) := by
  let F : DatasetCountProfile (Option (Fin d)) n → E d :=
    fun c => WithLp.toLp 2 (fun i => (c.val (some i) : ℝ))
  have hF : MemLp (fun z : DatasetCountProfile (Option (Fin d)) n × Y => F z.1) 2
      (iidCountLaw (categoricalLaw q) n ⊗ₘ M.countChannel) :=
    ((SimpleFunc.ofFinite F).memLp_of_isFiniteMeasure 2 _).comp_measurePreserving
      ⟨measurable_fst, Measure.fst_compProd _ _⟩
  have hc (i : Fin d) :
      (fun z : DatasetCountProfile (Option (Fin d)) n × Y => M.countMeanVector q z.2 i) =ᵐ[
        iidCountLaw (categoricalLaw q) n ⊗ₘ M.countChannel]
      (fun z => ((iidCountLaw (categoricalLaw q) n ⊗ₘ M.countChannel)[
        (fun w => F w.1) | (inferInstance : MeasurableSpace Y).comap Prod.snd] z) i) := by
    have hi := conditionalVector_inner (m := (inferInstance : MeasurableSpace Y).comap Prod.snd)
      hF (EuclideanSpace.basisFun (Fin d) ℝ i)
    simp only [EuclideanSpace.inner_basisFun_real] at hi
    exact (M.countMeanVector_coordinate_conditional q i).trans hi.symm
  filter_upwards [ae_all_iff.mpr hc] with z hz
  change M.countMeanVector q z.2 - F z.1 = _ - F z.1
  congr 1
  ext i
  exact hz i

/-- Actual iid and count residual versions agree after the count map, almost everywhere. -/
theorem Mechanism.countResidualVector_comp_counts (M : Mechanism (Option (Fin d)) Y n)
    (q : CategoricalParameter d) :
    (fun z : Dataset (Option (Fin d)) n × Y =>
      M.countResidualVector q (datasetCountProfile z.1, z.2)) =ᵐ[
      iidLaw (categoricalLaw q) n ⊗ₘ M.symmetrize.kernel]
      categoricalCountResidual q M.symmetrize.kernel := by
  let π := fun z : Dataset (Option (Fin d)) n × Y => (datasetCountProfile z.1, z.2)
  let F : DatasetCountProfile (Option (Fin d)) n × Y → E d :=
    fun z => WithLp.toLp 2 (fun i => (z.1.val (some i) : ℝ))
  have hπ := M.countChannel_joint_measurePreserving (categoricalLaw q)
  have hf : MemLp F 2 (iidCountLaw (categoricalLaw q) n ⊗ₘ M.countChannel) :=
    ((SimpleFunc.ofFinite (fun c : DatasetCountProfile (Option (Fin d)) n =>
      WithLp.toLp 2 (fun i : Fin d => (c.val (some i) : ℝ)))).memLp_of_isFiniteMeasure 2 _).comp_measurePreserving
        ⟨measurable_fst, Measure.fst_compProd _ _⟩
  have hp := condExp_comp_measurePreserving hπ measurable_snd.comap_le (hf.integrable (by norm_num))
  have hraw := hπ.quasiMeasurePreserving.ae (M.countResidualVector_eq_condExp q)
  have hid : ((inferInstance : MeasurableSpace Y).comap
      (Prod.snd : DatasetCountProfile (Option (Fin d)) n × Y → Y)).comap π =
      (inferInstance : MeasurableSpace Y).comap Prod.snd := by
    rw [MeasurableSpace.comap_comp]
    rfl
  rw [hid] at hp
  have hF : (fun z => F (π z)) = (fun z : Dataset (Option (Fin d)) n × Y => categoricalCountVector z.1) := rfl
  change (fun z => (iidCountLaw (categoricalLaw q) n ⊗ₘ M.countChannel)[F |
      (inferInstance : MeasurableSpace Y).comap Prod.snd] (π z)) =ᵐ[_]
    (iidLaw (categoricalLaw q) n ⊗ₘ M.symmetrize.kernel)[(fun z => F (π z)) |
      (inferInstance : MeasurableSpace Y).comap Prod.snd] at hp
  rw [hF] at hp
  filter_upwards [hraw, hp, categoricalCountResidual_eq_raw q M.symmetrize.kernel]
    with z hz hpz hrz
  rw [hrz, hz, hpz]
  rfl

/-- The exact residual Gram is unchanged by the actual count pushforward. -/
theorem Mechanism.countResidualGram_eq_iid (M : Mechanism (Option (Fin d)) Y n)
    (q : CategoricalParameter d) :
    M.countResidualGram q = operatorMatrix d
      (secondMoment (categoricalCountResidual q M.symmetrize.kernel)
        (categoricalCountResidual_memLp q M.symmetrize.kernel)) := by
  have hπ := M.countChannel_joint_measurePreserving (categoricalLaw q)
  have he := secondMoment_congr_ae ((M.countResidualVector_memLp q).comp_measurePreserving hπ)
    (categoricalCountResidual_memLp q M.symmetrize.kernel) (M.countResidualVector_comp_counts q)
  rw [secondMoment_comp_measurePreserving _ (M.countResidualVector_memLp q) _ hπ] at he
  exact congrArg (operatorMatrix d) he

/-- The canonical output Fisher formula now uses the very same residual Gram as the lower bound. -/
theorem Mechanism.countOutput_information_residual_normalized
    (M : Mechanism (Option (Fin d)) Y n) (q : CategoricalParameter d) (hn : 0 < n) :
    (n : ℝ)⁻¹ • operatorMatrix d
      (fisherInformation (kernelScore (iidScore (categoricalProbabilityScore q) n) M.symmetrize.kernel)) =
      categoricalPrecision q.val - categoricalPrecision q.val *
        ((n : ℝ)⁻¹ • M.countResidualGram q) * categoricalPrecision q.val := by
  rw [M.countResidualGram_eq_iid]
  exact categoricalOutput_information_residual_normalized q M.symmetrize.kernel hn

/-- Sharp transition contraction for the canonical output score of the symmetrized mechanism.
The error threshold is uniform in the private mechanism and in the compact interior parameter. -/
theorem categoricalOutput_transition_uniform
    (K : Set (CategoricalParameter d)) (hK : IsCompact K) (ρ : ℕ → ℝ)
    (hρ : Tendsto ρ atTop (𝓝[>] 0)) {lam : ℝ}
    (hlam : Tendsto (fun n : ℕ => (n : ℝ) * ρ n) atTop (𝓝 lam)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      ∀ M : Mechanism (Option (Fin d)) Y n, IsZCDP M (ρ n) →
      ∀ q ∈ K, ∃ J ∈ categoricalGramRegion d,
        (categoricalPrecision q.val - categoricalPrecision q.val *
          (categoricalPrecision q.val + (2 * ((n : ℝ) * ρ n)) • J)⁻¹ * categoricalPrecision q.val +
          ε • 1 - (n : ℝ)⁻¹ • operatorMatrix d
            (fisherInformation (kernelScore (iidScore (categoricalProbabilityScore q) n)
              M.symmetrize.kernel))).PosSemidef := by
  intro ε hε
  obtain ⟨B, hB⟩ := (hK.image ((operatorMatrix d).symm.continuous.comp
    categoricalPrecision_continuous)).isBounded.exists_norm_le
  let C := |B| + 1
  have hC : 0 < C := by dsimp [C]; positivity
  let η := ε / C ^ 2
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨N, hN⟩ := countResidualGram_uniform_lowerBound (Y := Y) K hK ρ hρ hlam η hη
  refine ⟨max N 1, ?_⟩
  intro n hn M hM q hq
  obtain ⟨J, hJ, hR⟩ := hN n (le_trans (le_max_left _ _) hn) M hM q hq
  let P := categoricalPrecision q.val
  have hP : ‖(operatorMatrix d).symm P‖ ≤ C :=
    (hB _ ⟨q, hq, rfl⟩).trans (by dsimp [C]; linarith [le_abs_self B])
  have herr := matrix_conjugate_identity_error P hη.le (show η * ‖(operatorMatrix d).symm P‖^2 ≤ ε from
    calc
      _ ≤ η * C^2 := mul_le_mul_of_nonneg_left
        ((sq_le_sq₀ (norm_nonneg _) hC.le).mpr hP) hη.le
      _ = ε := div_mul_cancel₀ ε (pow_ne_zero 2 hC.ne'))
  have hsym : P.transpose = P := (categoricalPrecision_posDef q.val q.property.1 q.property.2).isHermitian.eq
  have hc := hR.mul_mul_conjTranspose_same P
  have hsum := hc.add herr
  refine ⟨J, hJ, ?_⟩
  rw [M.countOutput_information_residual_normalized q (by omega)]
  convert! hsum using 1
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial, hsym, Matrix.mul_add,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one]
  dsimp only [P]
  abel

/-- One fixed DQM realization of the original mechanism's full output family.
The symmetrized channel supplies a reference measure but preserves every actual iid output law. -/
def Mechanism.categoricalCountOutput (M : Mechanism (Option (Fin d)) Y n) :
    DQMDensityModel (((iidLaw (Measure.count : Measure (Option (Fin d))) n).toFinite ⊗ₘ
      M.symmetrize.kernel).map Prod.snd) (openCategoricalSimplex d) :=
  (exists_categoricalDQMOutput_residual M.symmetrize.kernel (categoricalUniformParameter d)).choose

/-- The fixed model realizes the original, possibly nonsymmetric mechanism at every parameter. -/
theorem Mechanism.categoricalCountOutput_law (M : Mechanism (Option (Fin d)) Y n)
    (q : CategoricalParameter d) :
    (((iidLaw (Measure.count : Measure (Option (Fin d))) n).toFinite ⊗ₘ
      M.symmetrize.kernel).map Prod.snd).withDensity
        (fun y => (M.categoricalCountOutput.density q.val y : ENNReal)) =
      M.kernel ∘ₘ iidLaw (categoricalLaw q) n := by
  exact ((exists_categoricalDQMOutput_residual M.symmetrize.kernel
    (categoricalUniformParameter d)).choose_spec.1 q).trans (M.symmetrize_iidLaw (categoricalLaw q))

/-- The actual output model has the normalized information formula with the proven count Gram. -/
theorem Mechanism.categoricalCountOutput_information (M : Mechanism (Option (Fin d)) Y n)
    (q : CategoricalParameter d) (hn : 0 < n) :
    (n : ℝ)⁻¹ • operatorMatrix d (fisherInformation (M.categoricalCountOutput.score q)) =
      categoricalPrecision q.val - categoricalPrecision q.val *
        ((n : ℝ)⁻¹ • M.countResidualGram q) * categoricalPrecision q.val := by
  rw [M.countResidualGram_eq_iid]
  exact (exists_categoricalDQMOutput_residual M.symmetrize.kernel
    (categoricalUniformParameter d)).choose_spec.2.2 q hn

/-- Finite-alphabet transition contraction for the original mechanism's actual output DQM model.
The model is fixed before the compact set, budget sequence, tolerance and Gram witness are chosen.
Manuscript: `thm:trans-categorical-contraction`, `eq:trans-categorical-info-bound`. -/
theorem categoricalCountOutput_transition_contraction
    (K : Set (CategoricalParameter d)) (hK : IsCompact K) (ρ : ℕ → ℝ)
    (hρ : Tendsto ρ atTop (𝓝[>] 0)) {lam : ℝ}
    (hlam : Tendsto (fun n : ℕ => (n : ℝ) * ρ n) atTop (𝓝 lam)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      ∀ M : Mechanism (Option (Fin d)) Y n, IsZCDP M (ρ n) →
      ∀ q ∈ K, ∃ J ∈ categoricalGramRegion d,
        (categoricalPrecision q.val - categoricalPrecision q.val *
          (categoricalPrecision q.val + (2 * ((n : ℝ) * ρ n)) • J)⁻¹ * categoricalPrecision q.val +
          ε • 1 - (n : ℝ)⁻¹ • operatorMatrix d
            (fisherInformation (M.categoricalCountOutput.score q))).PosSemidef := by
  intro ε hε
  obtain ⟨N, hN⟩ := categoricalOutput_transition_uniform (Y := Y) K hK ρ hρ hlam ε hε
  refine ⟨max N 1, ?_⟩
  intro n hn M hM q hq
  have hn0 : 0 < n := by omega
  obtain ⟨J, hJ, h⟩ := hN n (le_trans (le_max_left _ _) hn) M hM q hq
  refine ⟨J, hJ, ?_⟩
  rw [M.categoricalCountOutput_information q hn0, ← M.countOutput_information_residual_normalized q hn0]
  exact h

end FormalDP
end

end
