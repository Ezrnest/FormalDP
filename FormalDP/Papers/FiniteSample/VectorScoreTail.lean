import FormalDP.Probability.UniformPMF
import FormalDP.Papers.FiniteSample.VectorScoreExperiment
import FormalDP.PrivateStatistics.ReplicatedRelease
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Probability.Moments.SubGaussian

/-! Directional truncated-score tails for the replaced latent row. -/

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace FormalDP

variable {d : ℕ}

/-- In its actual conditional sign law, the directional score is sub-Gaussian
with the squared norm of the direction as variance proxy. -/
theorem vectorScoreRowLaw_directionalSubgaussian (t : Fin d → ℝ) (ht : ∀ j, |t j| ≤ 1)
    (u : E d) :
    HasSubgaussianMGF (vectorSignRowDirectionalScore t u) ⟨‖u‖^2,sq_nonneg _⟩ (vectorScoreRowLaw t) := by
  let μ := vectorScoreRowLaw t
  let a (j : Fin d) (b : Bool) := (if b then (1:ℝ) else -1) - t j
  let f (j : Fin d) (x : Fin d → Bool) := u j * a j (x j)
  let c (j : Fin d) : ℝ≥0 := ⟨(u j)^2,sq_nonneg _⟩
  have hI : Integrable vectorSignRecordValue μ :=
    (integrable_const (Real.sqrt d)).mono' (measurable_of_finite _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => (vectorSignRecordValue_norm x).le)
  have hmean (j : Fin d) :
      (∫ x : Fin d → Bool, (if x j then (1:ℝ) else -1) ∂μ) = t j := by
    have hproj := ((EuclideanSpace.proj j).integral_comp_comm hI).symm
    change ((∫ x, vectorSignRecordValue x ∂μ) j) =
      ∫ x, vectorSignRecordValue x j ∂μ at hproj
    rw [vectorScoreRowLaw_mean t ht] at hproj
    simp_rw [vectorSignRecordValue_apply] at hproj
    exact hproj.symm
  have ha (j : Fin d) : HasSubgaussianMGF (fun x : Fin d → Bool => a j (x j)) 1 μ := by
    have hb : ∀ᵐ x : Fin d → Bool ∂μ, (if x j then (1:ℝ) else -1) ∈ Icc (-1) 1 :=
      Filter.Eventually.of_forall (fun x => by cases x j <;> norm_num)
    have h := hasSubgaussianMGF_of_mem_Icc (measurable_of_finite _).aemeasurable hb
    rw [hmean] at h
    have h₂ : ‖(2:ℝ)‖₊ = 2 := by apply NNReal.eq; norm_num
    simpa only [a, show (1-(-1):ℝ)=2 by norm_num,h₂,div_self (by norm_num : (2:ℝ≥0) ≠ 0),
      one_pow] using h
  have hi : iIndepFun (fun j (x : Fin d → Bool) => x j) μ := by
    unfold μ vectorScoreRowLaw
    exact iIndepFun_pi (fun _ => aemeasurable_id)
  have hif : iIndepFun f μ :=
    hi.comp (fun j b => u j*a j b) (fun _ => measurable_of_finite _)
  have hf (j : Fin d) : HasSubgaussianMGF (f j) (c j) μ := by
    have h := (ha j).const_mul (u j)
    change HasSubgaussianMGF (f j) (c j * 1) μ at h
    rwa [mul_one] at h
  have hs := HasSubgaussianMGF.sum_of_iIndepFun hif (s := Finset.univ) (fun j _ => hf j)
  have hc : ∑ j, c j = (⟨‖u‖^2,sq_nonneg _⟩ : ℝ≥0) := by
    apply NNReal.eq
    rw [NNReal.coe_sum]
    change ∑ j, (u j)^2 = ‖u‖^2
    exact (EuclideanSpace.real_norm_sq_eq u).symm
  rw [hc] at hs
  exact hs

/-- One-sided conditional Hoeffding bound at a multiple of the actual error
norm, including the degenerate zero direction. -/
theorem vectorScoreRowLaw_directionalTail_le (t : Fin d → ℝ) (ht : ∀ j, |t j| ≤ 1)
    (u : E d) {a : ℝ} (ha : 0 ≤ a) :
    (vectorScoreRowLaw t) {x | a*‖u‖ < vectorSignRowDirectionalScore t u x} ≤
      ENNReal.ofReal (Real.exp (-a^2/2)) := by
  by_cases hu : ‖u‖ = 0
  · have hz : u=0 := norm_eq_zero.mp hu
    simp [hz, vectorSignRowDirectionalScore]
  · let μ := vectorScoreRowLaw t
    have h := (vectorScoreRowLaw_directionalSubgaussian t ht u).measure_ge_le
      (show 0 ≤ a*‖u‖ by positivity)
    have hnorm : -(a*‖u‖)^2/(2*‖u‖^2) = -a^2/2 := by field_simp
    have he := ENNReal.ofReal_le_ofReal h
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at he
    change μ {x | a*‖u‖ ≤ vectorSignRowDirectionalScore t u x} ≤
      ENNReal.ofReal (Real.exp (-(a*‖u‖)^2/(2*‖u‖^2))) at he
    rw [hnorm] at he
    have hs : {x : Fin d → Bool | a*‖u‖ < vectorSignRowDirectionalScore t u x} ⊆
        {x : Fin d → Bool | a*‖u‖ ≤ vectorSignRowDirectionalScore t u x} := by
      intro x hx
      exact Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp hx))
    exact (measure_mono (μ := μ) hs).trans he

/-- The truncated conditional mean is at most the error norm multiplied by
the square root of the one-sided Hoeffding tail. -/
theorem vectorScoreRowLaw_directionalTruncated_le (t : Fin d → ℝ) (ht : ∀ j, |t j| ≤ 1)
    (u : E d) {a : ℝ} (ha : 0 ≤ a) :
    (∫⁻ x, if a*‖u‖ < vectorSignRowDirectionalScore t u x
      then ENNReal.ofReal (vectorSignRowDirectionalScore t u x) else 0 ∂vectorScoreRowLaw t) ≤
      ENNReal.ofReal (‖u‖*Real.exp (-a^2/4)) := by
  let μ := vectorScoreRowLaw t
  let T := vectorSignRowDirectionalScore t u
  let S := {x | a*‖u‖ < T x}
  let f (x : Fin d → Bool) := ENNReal.ofReal |T x|
  let g := S.indicator (fun _ => (1:ℝ≥0∞))
  have hf : Measurable f := measurable_of_finite _
  have hT : Measurable T := measurable_of_finite _
  have hS : MeasurableSet S := measurableSet_lt measurable_const hT
  have hg : Measurable g := measurable_const.indicator hS
  have hfg (x : Fin d → Bool) : f x*g x =
      if a*‖u‖<T x then ENNReal.ofReal (T x) else 0 := by
    by_cases hx : a*‖u‖<T x
    · have hT0 : 0 ≤ T x := le_trans (by positivity) hx.le
      have hmem : x ∈ S := hx
      simp [f,g,hmem,hx,abs_of_nonneg hT0]
    · have hmem : x ∉ S := hx
      simp [g,hx,hmem]
  have hnorm (x : Fin d → Bool) : f x ^ (2:ℕ) = ENNReal.ofReal ((T x)^2) := by
    unfold f
    rw [← ENNReal.ofReal_pow (abs_nonneg _),sq_abs]
  have hg₂ (x : Fin d → Bool) : g x ^ (2:ℕ) = g x := by
    by_cases hx : x ∈ S <;> simp [g,hx]
  have hI : Integrable (fun x => (T x)^2) μ :=
    (integrable_const (∑ x, (T x)^2)).mono' (measurable_of_finite _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact Finset.single_le_sum (fun z _ => sq_nonneg _) (Finset.mem_univ x))
  have hM₂ : (∫⁻ x, f x^(2:ℕ) ∂μ) ≤ ENNReal.ofReal (‖u‖^2) := by
    simp_rw [hnorm]
    rw [← ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (vectorScoreRowLaw_directionalMoments t ht u).2
  have hM₁ : (∫⁻ x, g x^(2:ℕ) ∂μ) ≤ ENNReal.ofReal (Real.exp (-a^2/2)) := by
    simp_rw [hg₂]
    unfold g
    rw [lintegral_indicator hS, lintegral_const, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter, one_mul]
    exact vectorScoreRowLaw_directionalTail_le t ht u ha
  have hmain := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf.aemeasurable hg.aemeasurable
  simp only [Pi.mul_apply, ENNReal.rpow_two] at hmain
  simp_rw [hfg] at hmain
  change (∫⁻ x, if a*‖u‖ < T x then ENNReal.ofReal (T x) else 0 ∂μ) ≤ _
  apply hmain.trans
  have hlhs := mul_le_mul' (ENNReal.rpow_le_rpow hM₂ (by norm_num : 0 ≤ (1/2:ℝ)))
    (ENNReal.rpow_le_rpow hM₁ (by norm_num : 0 ≤ (1/2:ℝ)))
  apply hlhs.trans_eq
  rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg ‖u‖) (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _) (by norm_num),
    ← ENNReal.ofReal_mul (by positivity), ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    Real.sqrt_sq (norm_nonneg _)]
  have he : Real.exp (-a^2/2) = (Real.exp (-a^2/4))^2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  rw [he, Real.sqrt_sq (Real.exp_nonneg _)]

variable {m : ℕ} {Y : Type*} [MeasurableSpace Y]

/-- The actual comparison score truncated at a multiple of the data-
dependent error norm has a conditional-integral upper bound. -/
theorem vectorScoreFreshKernel_directionalTruncated_le (M : Mechanism (Fin d → Bool) Y m)
    (i : Fin m) (U : (Fin d → ℝ) × Y → E d) (hU : Measurable U) {a : ℝ} (ha : 0 ≤ a) :
    (∫⁻ z : ((Fin d → ℝ) × Dataset (Fin d → Bool) m) × Y,
      if a*‖U (z.1.1,z.2)‖ < vectorSignRowDirectionalScore z.1.1 (U (z.1.1,z.2)) (z.1.2 i)
      then ENNReal.ofReal (vectorSignRowDirectionalScore z.1.1 (U (z.1.1,z.2)) (z.1.2 i)) else 0
      ∂((vectorScoreParameterLaw d ⊗ₘ vectorScoreRowsKernel d m) ⊗ₘ vectorScoreFreshKernel M i)) ≤
    ENNReal.ofReal (Real.exp (-a^2/4)) *
      (∫⁻ z : ((Fin d → ℝ) × Dataset (Fin d → Bool) m) × Y, ENNReal.ofReal ‖U (z.1.1,z.2)‖
        ∂((vectorScoreParameterLaw d ⊗ₘ vectorScoreRowsKernel d m) ⊗ₘ M.kernel.comap Prod.snd measurable_snd)) := by
  let T := Fin d → ℝ
  let X := Fin d → Bool
  let D := Dataset X m
  let J := (T × D) × Y
  let g (z : J) := (z.1.1, (z.1.2 i, z.2))
  let h (z : J) := (z.1.1,z.2)
  let dir (z : T × (X × Y)) := U (z.1,z.2.2)
  let S (z : T × (X × Y)) := vectorScoreDirectionalOutput U z
  let F (z : T × (X × Y)) := if a*‖dir z‖ < S z then ENNReal.ofReal (S z) else 0
  let G (z : T × Y) := ENNReal.ofReal ‖U z‖
  let c := ENNReal.ofReal (Real.exp (-a^2/4))
  let μ := vectorScoreParameterLaw d ⊗ₘ vectorScoreRowsKernel d m
  let K : Kernel (T × D) Y := M.kernel.comap Prod.snd measurable_snd
  let Q := vectorScoreFreshKernel M i
  have hg : Measurable g :=
    (measurable_fst.comp measurable_fst).prodMk
      (((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
  have hh : Measurable h := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hS : Measurable S := vectorScoreDirectionalOutput_measurable U hU
  have hdir : Measurable dir := hU.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hF : Measurable F :=
    hS.ennreal_ofReal.ite (measurableSet_lt (measurable_const.mul hdir.norm) hS) measurable_const
  have hG : Measurable G := hU.norm.ennreal_ofReal
  have hCG : Measurable (fun z => c*G z) := measurable_const.mul hG
  change (∫⁻ z, F (g z) ∂(μ ⊗ₘ Q)) ≤ c*(∫⁻ z, G (h z) ∂(μ ⊗ₘ K))
  have hCg : (∫⁻ z : J, c*G (h z) ∂(μ ⊗ₘ K)) = c*(∫⁻ z : J, G (h z) ∂(μ ⊗ₘ K)) :=
    lintegral_const_mul c (show Measurable (fun z : J => G (h z)) from hG.comp hh)
  rw [← hCg, ← lintegral_map hF hg, ← lintegral_map hCG hh,
    vectorScoreFreshKernel_removed_product, vectorScoreJoint_output_marginal,
    Measure.lintegral_compProd hF, Measure.lintegral_compProd hCG]
  have ht : ∀ᵐ t ∂vectorScoreParameterLaw d, ∀ j, |t j| ≤ 1 := by
    apply ae_all_iff.mpr
    intro j
    have hp := measurePreserving_eval (fun _ : Fin d => uniformHalfLaw) j
    filter_upwards [hp.quasiMeasurePreserving.ae uniformHalfLaw_ae_mem_Icc] with t ht
    exact abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
  apply lintegral_mono_ae
  filter_upwards [ht] with t ht
  rw [Kernel.prod_apply, lintegral_prod_symm' (fun z : X × Y => F (t,z))
    (hF.comp measurable_prodMk_left), vectorScoreRowKernel_apply]
  apply lintegral_mono
  intro y
  change (∫⁻ x, if a*‖U (t,y)‖ < vectorSignRowDirectionalScore t (U (t,y)) x
    then ENNReal.ofReal (vectorSignRowDirectionalScore t (U (t,y)) x) else 0 ∂vectorScoreRowLaw t) ≤
    c*ENNReal.ofReal ‖U (t,y)‖
  change _ ≤ ENNReal.ofReal (Real.exp (-a^2/4))*ENNReal.ofReal ‖U (t,y)‖
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), mul_comm (Real.exp _) ‖U (t,y)‖]
  exact vectorScoreRowLaw_directionalTruncated_le t ht (U (t,y)) ha

variable {n : ℕ}

private theorem vectorScoreReplicated_editMultiplier_secondMoment {ε : ℝ} (hε : 0 ≤ ε)
    (hε₁ : ε ≤ 1) [NeZero m] (i : Fin m) :
    (∫ labels : Dataset (Fin m) n, Real.exp ((datasetCounts labels i:ℝ)*ε)^2
        ∂iidLaw (uniformOfFintype (Fin m)).toMeasure n) ≤
      Real.exp ((Real.exp 1+1)*((n:ℝ)*(Real.exp ε-1)/m)) := by
  have he (labels : Dataset (Fin m) n) : Real.exp ((datasetCounts labels i:ℝ)*ε)^2 =
      Real.exp ((datasetCounts labels i:ℝ)*(2*ε)) := by
    rw [pow_two,← Real.exp_add]
    congr 1
    ring
  simp_rw [he]
  rw [replicatedSample_labelCount_expMoment]
  let x := ((m:ℝ)⁻¹)*(Real.exp (2*ε)-1)
  have hε' : 0 ≤ Real.exp (2*ε)-1 := sub_nonneg.mpr (Real.one_le_exp (by positivity))
  have hx : 0 ≤ x := mul_nonneg (by positivity) hε'
  have hbe : 1+x ≤ Real.exp x := by simpa [add_comm] using Real.add_one_le_exp x
  have hv : 0 ≤ Real.exp ε-1 := sub_nonneg.mpr (Real.one_le_exp hε)
  have hsq : Real.exp (2*ε)-1 = (Real.exp ε-1)*(Real.exp ε+1) := by
    rw [show 2*ε=ε+ε by ring,Real.exp_add]
    ring
  have hcomp : Real.exp (2*ε)-1 ≤ (Real.exp ε-1)*(Real.exp 1+1) := by
    rw [hsq]
    exact mul_le_mul_of_nonneg_left (by linarith only [Real.exp_le_exp.mpr hε₁]) hv
  calc
    (1+x)^n ≤ (Real.exp x)^n := pow_le_pow_left₀ (by positivity) hbe _
    _ = Real.exp ((n:ℝ)*x) := (Real.exp_natCast_mul n x).symm
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ (n:ℝ)*((m:ℝ)⁻¹)*((Real.exp ε-1)*(Real.exp 1+1)) := by
          dsimp [x]; rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_left hcomp (by positivity)
        _ = _ := by ring

/-- Weighted truncated-score bound averaged over the actual sampled labels.
No independence between the edit count and the private estimator is assumed. -/
theorem vectorScoreReplicated_directionalTruncated_weighted_le
    [NeZero m] (M : Mechanism (Fin d → Bool) Y n) (i : Fin m)
    (U : (Fin d → ℝ) × Y → E d) (hU : Measurable U)
    {a ε R : ℝ} (ha : 0 ≤ a) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (hR : 0 ≤ R)
    (hMoment :
      (∫⁻ labels : Dataset (Fin m) n,
        (∫⁻ z : ((Fin d → ℝ) × Dataset (Fin d → Bool) m) × Y, ENNReal.ofReal (‖U (z.1.1,z.2)‖^2)
          ∂((vectorScoreParameterLaw d ⊗ₘ vectorScoreRowsKernel d m) ⊗ₘ
            (replicatedMechanism M labels).kernel.comap Prod.snd measurable_snd))
        ∂iidLaw (uniformOfFintype (Fin m)).toMeasure n) ≤ ENNReal.ofReal R) :
    (∫⁻ labels : Dataset (Fin m) n, ENNReal.ofReal (Real.exp ((datasetCounts labels i:ℝ)*ε)) *
      (∫⁻ z : ((Fin d → ℝ) × Dataset (Fin d → Bool) m) × Y,
        if a*‖U (z.1.1,z.2)‖ < vectorSignRowDirectionalScore z.1.1 (U (z.1.1,z.2)) (z.1.2 i)
        then ENNReal.ofReal (vectorSignRowDirectionalScore z.1.1 (U (z.1.1,z.2)) (z.1.2 i)) else 0
        ∂((vectorScoreParameterLaw d ⊗ₘ vectorScoreRowsKernel d m) ⊗ₘ
          vectorScoreFreshKernel (replicatedMechanism M labels) i))
      ∂iidLaw (uniformOfFintype (Fin m)).toMeasure n) ≤
      ENNReal.ofReal (Real.sqrt R*Real.exp ((Real.exp 1+1)/2*((n:ℝ)*(Real.exp ε-1)/m)-a^2/4)) := by
  let Lb := Dataset (Fin m) n
  let Z := ((Fin d → ℝ) × Dataset (Fin d → Bool) m) × Y
  let μ : Measure Lb := iidLaw (uniformOfFintype (Fin m)).toMeasure n
  let P (labels : Lb) : Measure Z := (vectorScoreParameterLaw d ⊗ₘ vectorScoreRowsKernel d m) ⊗ₘ
    (replicatedMechanism M labels).kernel.comap Prod.snd measurable_snd
  let K : Kernel Lb Z := Kernel.ofFunOfCountable P
  letI : IsMarkovKernel K := ⟨fun labels => by
    change IsProbabilityMeasure (P labels)
    dsimp [P]
    infer_instance⟩
  let ν := μ ⊗ₘ K
  let A := ((n:ℝ)*(Real.exp ε-1)/m)
  let c := ENNReal.ofReal (Real.exp (-a^2/4))
  let f (z : Lb × Z) := ENNReal.ofReal (Real.exp ((datasetCounts z.1 i:ℝ)*ε))
  let g (z : Lb × Z) := ENNReal.ofReal ‖U (z.2.1.1,z.2.2)‖
  have hf : Measurable f := (measurable_of_finite (fun labels : Lb =>
    ENNReal.ofReal (Real.exp ((datasetCounts labels i:ℝ)*ε)))).comp measurable_fst
  have hg : Measurable g := ((hU.comp
    ((measurable_fst.comp (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd))).norm).ennreal_ofReal
  have hM : (∫⁻ z, f z*g z ∂ν) ≤
      ENNReal.ofReal (Real.sqrt R * Real.exp ((Real.exp 1+1)/2*A)) := by
    have hf₂ (z : Lb × Z) : f z^(2:ℕ) = ENNReal.ofReal (Real.exp ((datasetCounts z.1 i:ℝ)*ε)^2) := by
      unfold f
      rw [ENNReal.ofReal_pow (Real.exp_nonneg _)]
    have hg₂ (z : Lb × Z) : g z^(2:ℕ) = ENNReal.ofReal (‖U (z.2.1.1,z.2.2)‖^2) := by
      unfold g
      rw [ENNReal.ofReal_pow (norm_nonneg _)]
    have hF : (∫⁻ z, f z^(2:ℕ) ∂ν) ≤ ENNReal.ofReal (Real.exp ((Real.exp 1+1)*A)) := by
      rw [Measure.lintegral_compProd (hf.pow_const _)]
      simp_rw [hf₂,lintegral_const]
      have hU (labels : Lb) : K labels Set.univ = 1 := by
        change P labels Set.univ = 1
        exact measure_univ
      simp_rw [hU,mul_one]
      rw [← ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
        (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (vectorScoreReplicated_editMultiplier_secondMoment (n := n) hε hε₁ i)
    have hG : (∫⁻ z, g z^(2:ℕ) ∂ν) ≤ ENNReal.ofReal R := by
      rw [Measure.lintegral_compProd (hg.pow_const _)]
      simp_rw [hg₂]
      exact hMoment
    have hv := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two hf.aemeasurable hg.aemeasurable
    simp only [Pi.mul_apply,ENNReal.rpow_two] at hv
    apply hv.trans
    have he := mul_le_mul' (ENNReal.rpow_le_rpow hF (by norm_num : 0 ≤ (1/2:ℝ)))
      (ENNReal.rpow_le_rpow hG (by norm_num : 0 ≤ (1/2:ℝ)))
    apply he.trans_eq
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _) (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg hR (by norm_num), ← ENNReal.ofReal_mul (by positivity),
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    have he' : Real.exp ((Real.exp 1+1)*A) = (Real.exp ((Real.exp 1+1)/2*A))^2 := by
      rw [pow_two,← Real.exp_add]
      congr 1
      ring
    rw [he', Real.sqrt_sq (Real.exp_nonneg _), mul_comm]
  calc
    _ ≤ ∫⁻ labels : Lb, ENNReal.ofReal (Real.exp ((datasetCounts labels i:ℝ)*ε)) *
      (c*(∫⁻ z : Z, ENNReal.ofReal ‖U (z.1.1,z.2)‖ ∂P labels)) ∂μ := by
        apply lintegral_mono
        intro labels
        exact mul_le_mul_right (vectorScoreFreshKernel_directionalTruncated_le
          (replicatedMechanism M labels) i U hU ha) _
    _ = c * (∫⁻ z, f z*g z ∂ν) := by
      rw [Measure.lintegral_compProd (hf.fun_mul hg), ← lintegral_const_mul c (measurable_of_finite _)]
      apply lintegral_congr
      intro labels
      have hf' : (∫⁻ z : Z, f (labels,z)*g (labels,z) ∂K labels) =
          ENNReal.ofReal (Real.exp ((datasetCounts labels i:ℝ)*ε)) *
            (∫⁻ z : Z, g (labels,z) ∂P labels) :=
        by
          change (∫⁻ z : Z, ENNReal.ofReal (Real.exp ((datasetCounts labels i:ℝ)*ε)) * g (labels,z) ∂P labels) = _
          exact lintegral_const_mul _
            (show Measurable (fun z : Z => g (labels,z)) from hg.comp measurable_prodMk_left)
      rw [hf']
      ac_rfl
    _ ≤ c*ENNReal.ofReal (Real.sqrt R*Real.exp ((Real.exp 1+1)/2*A)) := mul_le_mul_right hM _
    _ = _ := by
      unfold c
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      have he : Real.exp ((Real.exp 1+1)/2*A-a^2/4) =
          Real.exp (-a^2/4)*Real.exp ((Real.exp 1+1)/2*A) := by
        rw [← Real.exp_add]
        congr 1
        ring
      change _ = ENNReal.ofReal (Real.sqrt R*Real.exp ((Real.exp 1+1)/2*A-a^2/4))
      rw [he]
      congr 1
      ring

end FormalDP
end
