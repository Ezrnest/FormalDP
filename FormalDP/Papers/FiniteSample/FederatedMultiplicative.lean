import FormalDP.Papers.FiniteSample.FederatedRates
import FormalDP.Privacy.ApproximateDPLaplace
import FormalDP.Privacy.IndependentSiteProduct
import FormalDP.Statistics.Estimation.WeightedAffine
import FormalDP.Statistics.Models.BernoulliSample

/-! The multiplicative privacy branch for the heterogeneous affine site models. -/

noncomputable section
open Set MeasureTheory ProbabilityTheory Classical

namespace FormalDP

variable {X : Type*} [MeasurableSpace X] {n : ℕ}

/-- Ordinary empirical mean of a real-valued record statistic. -/
def federatedSiteSampleMean (f : X → ℝ) (S : Dataset X n) : ℝ :=
  (n:ℝ)⁻¹ * ∑ i, f (S i)

theorem measurable_federatedSiteSampleMean (f : X → ℝ) (hf : Measurable f) :
    Measurable (federatedSiteSampleMean (n := n) f) := by
  unfold federatedSiteSampleMean
  fun_prop

omit [MeasurableSpace X] in
theorem federatedSiteSampleMean_sensitivity (f : X → ℝ) {d : ℝ}
    (hf : ∀ x y, |f x-f y| ≤ d) (S T : Dataset X n) (hST : Adjacent S T) :
    |federatedSiteSampleMean f S-federatedSiteSampleMean f T| ≤ d/(n:ℝ) := by
  obtain ⟨j,_,he⟩ := hST
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  unfold federatedSiteSampleMean
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  have hsum : (∑ i : Fin n, (f (S i)-f (T i))) = f (S j)-f (T j) := by
    apply Finset.sum_eq_single j
    · intro i _ hne
      rw [he i hne, sub_self]
    · simp
  rw [hsum, abs_mul, abs_of_nonneg (inv_nonneg.mpr hn.le)]
  simpa [div_eq_mul_inv,mul_comm] using mul_le_mul_of_nonneg_left (hf (S j) (T j)) (inv_nonneg.mpr hn.le)

/-- Add independent Laplace noise at the exact sensitivity over budget. -/
def federatedSiteLaplaceRelease (f : X → ℝ) (hf : Measurable f) (d ε : ℝ) : Mechanism X ℝ n :=
  laplaceRelease (federatedSiteSampleMean f) (measurable_federatedSiteSampleMean f hf) (d/((n:ℝ)*ε))

theorem federatedSiteLaplaceRelease_isApproxDP (f : X → ℝ) (hf : Measurable f) (hn : 0 < n)
    {d ε : ℝ} (hd : 0 < d) (hε : 0 < ε) (hsens : ∀ x y, |f x-f y| ≤ d) :
    IsApproxDP (federatedSiteLaplaceRelease (n := n) f hf d ε) ε 0 := by
  have h := isApproxDP_laplaceRelease_of_sensitivity (n := n) (federatedSiteSampleMean f)
    (measurable_federatedSiteSampleMean f hf) hε
    (show 0 < d/(n:ℝ) by positivity) (federatedSiteSampleMean_sensitivity f hsens)
  have he : d/(n:ℝ)/ε = d/((n:ℝ)*ε) := by ring
  simpa only [federatedSiteLaplaceRelease, he] using h

private theorem site_bound_memLp (f : X → ℝ) (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1)
    (μ : Measure X) [IsProbabilityMeasure μ] :
    MemLp f 2 μ :=
  MemLp.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ (fun x => by simpa [Real.norm_eq_abs] using hb x))

private theorem federatedSiteSampleMean_moments (f : X → ℝ) (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ 1) (hn : 0 < n)
    (P : Fin n → Measure X) [∀ i, IsProbabilityMeasure (P i)]
    (m : ℝ) (hm : ∀ i, ∫ x, f x ∂P i = m) :
    MemLp (federatedSiteSampleMean f) 2 (Measure.pi P) ∧
    (∫ S, federatedSiteSampleMean f S ∂Measure.pi P) = m ∧
    variance (federatedSiteSampleMean f) (Measure.pi P) ≤ 1/(n:ℝ) := by
  let g (i : Fin n) (S : Dataset X n) := f (S i)
  have hg (i : Fin n) : MemLp (g i) 2 (Measure.pi P) :=
    (site_bound_memLp f hf hb (P i)).comp_measurePreserving (measurePreserving_eval P i)
  have hsum : MemLp (fun S : Dataset X n => ∑ i, g i S) 2 (Measure.pi P) :=
    memLp_finsetSum Finset.univ (fun i _ => hg i)
  have hn₀ : (0:ℝ) < n := by exact_mod_cast hn
  refine ⟨hsum.const_mul _, ?_, ?_⟩
  · unfold federatedSiteSampleMean
    rw [integral_const_mul, integral_finsetSum]
    · have he (i : Fin n) : (∫ S : Dataset X n, f (S i) ∂Measure.pi P) = m := by
        rw [← hm i]
        have hmap := (measurePreserving_eval P i).map_eq
        have he := integral_map (μ := Measure.pi P) (measurable_pi_apply i).aemeasurable
          (f := f) hf.aestronglyMeasurable
        rw [hmap] at he
        exact he.symm
      simp_rw [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hn₀.ne', one_mul]
    · exact fun i _ => (hg i).integrable (by norm_num)
  · have hv (i : Fin n) : variance f (P i) ≤ 1 := by
      have he (x : X) : f x ∈ Icc (-1:ℝ) 1 := abs_le.mp (hb x)
      simpa using variance_le_sq_of_bounded (μ := P i) (ae_of_all _ he) hf.aemeasurable
    have hs := variance_sum_pi (μ := P) (fun i => site_bound_memLp f hf hb (P i))
    have he : (∑ i, g i) = (fun S : Dataset X n => ∑ i, g i S) := by
      funext S; rw [Finset.sum_apply]
    change variance (∑ i, g i) (Measure.pi P) = _ at hs
    rw [he] at hs
    unfold federatedSiteSampleMean
    rw [variance_const_mul, hs]
    calc
      _ ≤ ((n:ℝ)⁻¹)^2 * (n:ℝ) := mul_le_mul_of_nonneg_left
        (by simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] using
          (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hv i))) (sq_nonneg _)
      _ = _ := by field_simp

theorem federatedSiteLaplaceRelease_law (f : X → ℝ) (hf : Measurable f) (d ε : ℝ)
    (μ : Measure (Dataset X n)) [IsProbabilityMeasure μ] :
    μ.bind (federatedSiteLaplaceRelease f hf d ε).kernel =
      (μ.prod standardLaplaceLaw).map
        (fun z => federatedSiteSampleMean f z.1+(d/((n:ℝ)*ε))*z.2) := by
  ext A hA
  let F (z : Dataset X n × ℝ) := federatedSiteSampleMean f z.1+(d/((n:ℝ)*ε))*z.2
  have hF : Measurable F :=
    ((measurable_federatedSiteSampleMean f hf).comp measurable_fst).add (measurable_const.mul measurable_snd)
  rw [Measure.bind_apply hA (Kernel.aemeasurable _), Measure.map_apply hF hA,
    Measure.prod_apply (hF hA)]
  apply lintegral_congr
  intro S
  rw [federatedSiteLaplaceRelease, laplaceRelease_apply, laplaceLocationLaw,
    Measure.map_apply (by fun_prop) hA]
  rfl

/-- Exact unbiasedness and the usual sampling-plus-Laplace variance bound
for independent but potentially nonidentically distributed records. -/
theorem federatedSiteLaplaceRelease_moments (f : X → ℝ) (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1)
    (hn : 0 < n) (d ε : ℝ)
    (P : Fin n → Measure X) [∀ i, IsProbabilityMeasure (P i)] (m : ℝ)
    (hm : ∀ i, ∫ x, f x ∂P i = m) :
    let μ := (Measure.pi P).bind (federatedSiteLaplaceRelease f hf d ε).kernel
    MemLp (id : ℝ → ℝ) 2 μ ∧ (∫ y, y ∂μ) = m ∧
      variance (id : ℝ → ℝ) μ ≤ 1/(n:ℝ) + 2*(d/((n:ℝ)*ε))^2 := by
  dsimp only
  rw [federatedSiteLaplaceRelease_law f hf d ε]
  let ν := Measure.pi P
  let a := d/((n:ℝ)*ε)
  let F (z : Dataset X n × ℝ) := federatedSiteSampleMean f z.1+a*z.2
  have hF : Measurable F :=
    ((measurable_federatedSiteSampleMean f hf).comp measurable_fst).add (measurable_const.mul measurable_snd)
  obtain ⟨hmQ,hmean,hvar⟩ := federatedSiteSampleMean_moments f hf hb hn P m hm
  have hNoise : MemLp (fun z : ℝ => z) 2 standardLaplaceLaw :=
    (memLp_two_iff_integrable_sq (by fun_prop)).mpr standardLaplaceLaw_integrable_sq
  have hNoise' : MemLp (fun z : ℝ => a*z) 2 standardLaplaceLaw := hNoise.const_mul _
  have hLP : MemLp F 2 (ν.prod standardLaplaceLaw) :=
    (hmQ.comp_fst standardLaplaceLaw).add (hNoise'.comp_snd ν)
  refine ⟨?_, ?_, ?_⟩
  · exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable hF.aemeasurable).mpr hLP
  · rw [integral_map (f := fun y : ℝ => y) hF.aemeasurable (by fun_prop)]
    change (∫ x, F x ∂(ν.prod standardLaplaceLaw)) = _
    unfold F
    rw [integral_add ((hmQ.comp_fst standardLaplaceLaw).integrable (by norm_num))
      ((hNoise'.comp_snd ν).integrable (by norm_num)), integral_fun_fst, integral_fun_snd,
      probReal_univ, probReal_univ, one_smul, one_smul, integral_const_mul, standardLaplaceLaw_integral_id,
      mul_zero, add_zero]
    exact hmean
  · rw [variance_map measurable_id.aemeasurable hF.aemeasurable, Function.id_comp]
    change variance F (ν.prod standardLaplaceLaw) ≤ _
    unfold F
    rw [variance_add_prod hmQ hNoise', variance_const_mul,
      variance_eq_integral hNoise.aemeasurable]
    simp only [standardLaplaceLaw_integral_id, sub_zero, standardLaplaceLaw_integral_sq]
    linarith only [hvar]

/-- The multiplicative Fisher weight converts the sampling-plus-Laplace
variance to a universal constant over the full positive privacy range. -/
theorem federatedMultiplicativeWeight_mul_laplace_variance (n : ℕ) (hn : 0 < n)
    {ε d : ℝ} (hε : 0 < ε) (hd : d ∈ Icc (0:ℝ) 2) :
    federatedMultiplicativeWeight n ε * (1/(n:ℝ)+2*(d/((n:ℝ)*ε))^2) ≤ 33 := by
  let N : ℝ := n
  let b := federatedMultiplicativeWeight n ε
  have hN : 0 < N := by dsimp [N]; exact_mod_cast hn
  have hN₁ : 1 ≤ N := by dsimp [N]; exact_mod_cast Nat.succ_le_of_lt hn
  have hb₀ : 0 ≤ b := mul_nonneg hN.le (le_min (by norm_num) (by positivity))
  have hbn : b ≤ N := by
    change N * min 1 (N*(Real.exp ε-1)^2) ≤ N
    calc
      _ ≤ N*1 := mul_le_mul_of_nonneg_left (min_le_left _ _) hN.le
      _ = _ := mul_one _
  have hbN : b/N ≤ 1 := (div_le_one₀ hN).mpr hbn
  have hε₀ : 0 < N*ε := mul_pos hN hε
  have hd1 : (d/(N*ε))^2 ≤ (2/(N*ε))^2 :=
    (sq_le_sq₀ (div_nonneg hd.1 hε₀.le) (by positivity)).mpr (div_le_div_of_nonneg_right hd.2 hε₀.le)
  have hnoise : b/((N*ε)^2) ≤ 4 := by
    by_cases hε1 : ε ≤ 1
    · have hE : 0 ≤ Real.exp ε-1 := sub_nonneg.mpr (Real.one_le_exp hε.le)
      have hAbs := Real.abs_exp_sub_one_le (x := ε) (by rw [abs_of_pos hε]; exact hε1)
      rw [abs_of_nonneg hE, abs_of_pos hε] at hAbs
      have hSq := (sq_le_sq₀ hE (show 0 ≤ 2*ε by positivity)).mpr hAbs
      have hb' : b ≤ N*(N*(Real.exp ε-1)^2) := mul_le_mul_of_nonneg_left (min_le_right _ _) hN.le
      apply (div_le_iff₀ (sq_pos_of_pos hε₀)).mpr
      calc
        _ ≤ N*(N*(Real.exp ε-1)^2) := hb'
        _ ≤ N*(N*(2*ε)^2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSq hN.le) hN.le
        _ = _ := by ring
    · have hone : 1 ≤ N*ε := by nlinarith only [hN₁, le_of_not_ge hε1, mul_nonneg (sub_nonneg.mpr hN₁) (sub_nonneg.mpr (le_of_not_ge hε1))]
      have hNε : N ≤ N*ε := by
        simpa [mul_one] using mul_le_mul_of_nonneg_left (le_of_not_ge hε1) hN.le
      have hsq : N*ε ≤ (N*ε)^2 := by nlinarith only [hone, mul_nonneg (sub_nonneg.mpr hone) hε₀.le]
      apply (div_le_iff₀ (sq_pos_of_pos hε₀)).mpr
      exact (hbn.trans (hNε.trans hsq)).trans (by nlinarith only [sq_nonneg (N*ε)])
  change b * (1/N+2*(d/(N*ε))^2) ≤ _
  calc
    _ ≤ b * (1/N+2*(2/(N*ε))^2) :=
      mul_le_mul_of_nonneg_left (by nlinarith only [hd1]) hb₀
    _ = b/N+8*(b/(N*ε)^2) := by ring
    _ ≤ _ := by linarith only [hbN,hnoise]

/-- Sites with no multiplicative information need only send a fixed value. -/
def federatedMultiplicativeSiteRelease (f : X → ℝ) (hf : Measurable f) (d ε slope : ℝ) :
    Mechanism X ℝ n :=
  if 0 < ε ∧ slope ≠ 0 then federatedSiteLaplaceRelease f hf d ε
  else Mechanism.deterministic (fun _ => 0) measurable_const

theorem federatedMultiplicativeSiteRelease_isApproxDP (f : X → ℝ) (hf : Measurable f)
    (hn : 0 < n) {d ε slope : ℝ} (hd : 0 < d) (hε : 0 ≤ ε)
    (hsens : ∀ x y, |f x-f y| ≤ d) :
    IsApproxDP (federatedMultiplicativeSiteRelease (n := n) f hf d ε slope) ε 0 := by
  unfold federatedMultiplicativeSiteRelease
  split_ifs with h
  · exact federatedSiteLaplaceRelease_isApproxDP f hf hn hd h.1 hsens
  · exact isApproxDP_constant 0 ε 0 hε le_rfl

private theorem constantZero_law (P : Measure (Dataset X n)) [IsProbabilityMeasure P] :
    P.bind (Mechanism.deterministic (fun _ : Dataset X n => (0:ℝ)) measurable_const).kernel = Measure.dirac 0 := by
  ext A hA
  rw [Measure.bind_apply hA (Kernel.aemeasurable _)]
  simp_rw [Mechanism.deterministic_apply]
  simp

section Sites

variable {ι : Type*} [Fintype ι] {D : ι → Type*} [∀ i, MeasurableSpace (D i)]

/-- Product release for the full heterogeneous database, with independent
site noise and no information from zero-allowance or zero-slope sites. -/
def federatedMultiplicativeReport (n : ι → ℕ) (ε d slope : ι → ℝ)
    (f : ∀ i, D i → ℝ) (hf : ∀ i, Measurable (f i)) :
    Kernel ((i : ι) → Dataset (D i) (n i)) (ι → ℝ) :=
  independentSiteKernel (fun i => (federatedMultiplicativeSiteRelease (n := n i) (f i) (hf i)
    (d i) (ε i) (slope i)).kernel)

instance (n : ι → ℕ) (ε d slope : ι → ℝ) (f : ∀ i, D i → ℝ) (hf : ∀ i, Measurable (f i)) :
    IsMarkovKernel (federatedMultiplicativeReport n ε d slope f hf) := by
  unfold federatedMultiplicativeReport
  infer_instance

theorem federatedMultiplicativeReport_isApproxDP (n : ι → ℕ) (ε d slope : ι → ℝ)
    (f : ∀ i, D i → ℝ) (hf : ∀ i, Measurable (f i))
    (hn : ∀ i, 0 < n i) (hε : ∀ i, 0 ≤ ε i) (hd : ∀ i, 0 < d i)
    (hsens : ∀ i x y, |f i x-f i y| ≤ d i) (i : ι) :
    IsApproxDPKernel (federatedMultiplicativeReport n ε d slope f hf)
      (fun S T => Adjacent (S i) (T i) ∧ ∀ j, j ≠ i → S j = T j) (ε i) 0 := by
  unfold federatedMultiplicativeReport
  let K (j : ι) : Kernel (Dataset (D j) (n j)) ℝ :=
    (federatedMultiplicativeSiteRelease (f j) (hf j) (d j) (ε j) (slope j)).kernel
  letI (j : ι) : IsMarkovKernel (K j) := by dsimp [K]; infer_instance
  have hDP : IsApproxDPKernel (K i) Adjacent (ε i) 0 :=
    federatedMultiplicativeSiteRelease_isApproxDP (f i) (hf i) (hn i) (hd i) (hε i) (hsens i)
  exact independentSiteKernel_isApproxDP K i Adjacent hDP

theorem federatedMultiplicativeReport_law (n : ι → ℕ) (ε d slope : ι → ℝ)
    (f : ∀ i, D i → ℝ) (hf : ∀ i, Measurable (f i))
    (P : ∀ i, Fin (n i) → Measure (D i)) [∀ i j, IsProbabilityMeasure (P i j)] :
    (Measure.pi (fun i => Measure.pi (P i))).bind (federatedMultiplicativeReport n ε d slope f hf) =
      Measure.pi (fun i => (Measure.pi (P i)).bind
        (federatedMultiplicativeSiteRelease (f i) (hf i) (d i) (ε i) (slope i)).kernel) := by
  unfold federatedMultiplicativeReport
  rw [independentSiteKernel_product_bind]

private theorem federatedMultiplicativeWeight_nonneg_local (n : ℕ) (ε : ℝ) :
    0 ≤ federatedMultiplicativeWeight n ε :=
  mul_nonneg (Nat.cast_nonneg n) (le_min (by norm_num) (by positivity))

/-- Weighted affine estimator for the actual independent one-round Laplace
reports, with omitted sites and the center branch included. -/
theorem federatedMultiplicativeReport_risk (n : ι → ℕ) (ε d s m : ι → ℝ)
    (f : ∀ i, D i → ℝ) (hf : ∀ i, Measurable (f i))
    (hn : ∀ i, 0 < n i) (hε : ∀ i, 0 ≤ ε i) (hd : ∀ i, d i ∈ Icc (0:ℝ) 2)
    (hb : ∀ i x, |f i x| ≤ 1) (θ₀ h : ℝ) (hh : 0 ≤ h)
    (hD : 0 < ∑ i, federatedMultiplicativeWeight (n i) (ε i) * s i^2) :
    ∃ g : (ι → ℝ) → ℝ, Measurable g ∧
      ∀ θ ∈ Icc (θ₀-h) (θ₀+h),
      ∀ (P : ∀ i, Fin (n i) → Measure (D i)) [∀ i j, IsProbabilityMeasure (P i j)],
        (∀ i j, ∫ x, f i x ∂(P i j) = m i + s i*(θ-θ₀)) →
        Integrable (fun y => (g y-θ)^2) ((Measure.pi (fun i => Measure.pi (P i))).bind
          (federatedMultiplicativeReport n ε d s f hf)) ∧
        (∫ y, (g y-θ)^2 ∂((Measure.pi (fun i => Measure.pi (P i))).bind
          (federatedMultiplicativeReport n ε d s f hf))) ≤
          33 * min (h^2) (1 / ∑ i, federatedMultiplicativeWeight (n i) (ε i) * s i^2) := by
  let c (i : ι) := federatedMultiplicativeWeight (n i) (ε i)
  let B := ∑ i, c i * s i^2
  let active (i : ι) : Prop := 0 < ε i ∧ s i ≠ 0
  let s' (i : ι) := if active i then s i else 0
  let m' (i : ι) := if active i then m i else 0
  have hB : 0 < B := hD
  have hc (i : ι) : 0 ≤ c i := federatedMultiplicativeWeight_nonneg_local _ _
  have hterm (i : ι) (hi : ¬ active i) : c i * s i ^ 2 = 0 := by
    by_cases hε₀ : 0 < ε i
    · have hs₀ : s i = 0 := by by_contra he; exact hi ⟨hε₀,he⟩
      simp [hs₀]
    · have h0 : ε i = 0 := le_antisymm (le_of_not_gt hε₀) (hε i)
      simp [c, federatedMultiplicativeWeight, h0]
  have hB' : (∑ i, c i * s' i ^ 2) = B := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : active i
    · simp [s',hi]
    · simp [s',hi,hterm i hi]
  by_cases hcenter : h^2 ≤ 1/B
  · refine ⟨fun _ => θ₀, measurable_const,?_⟩
    intro θ hθ P _ _
    refine ⟨integrable_const _,?_⟩
    have hA : |θ₀-θ| ≤ h := by
      rw [abs_le]
      exact ⟨by linarith only [hθ.2], by linarith only [hθ.1]⟩
    have he : (θ₀-θ)^2 ≤ h^2 := by
      rw [← sq_abs (θ₀-θ)]
      exact (sq_le_sq₀ (abs_nonneg _) hh).mpr hA
    have hmin : min (h^2) (1/B) = h^2 := min_eq_left hcenter
    change _ ≤ 33 * min (h^2) (1/B)
    rw [hmin, integral_const, probReal_univ, one_smul]
    exact he.trans (by nlinarith only [sq_nonneg h])
  · refine ⟨federatedWeightedReadout c s' m' θ₀, measurable_federatedWeightedReadout c s' m' θ₀,?_⟩
    intro θ hθ P _ hm
    rw [federatedMultiplicativeReport_law]
    let μ (i : ι) := (Measure.pi (P i)).bind
        (federatedMultiplicativeSiteRelease (f i) (hf i) (d i) (ε i) (s i)).kernel
    haveI (i : ι) : IsProbabilityMeasure (μ i) := by dsimp [μ]; infer_instance
    have hlaw (i : ι) (hi : ¬active i) : μ i = Measure.dirac (0:ℝ) := by
      unfold μ federatedMultiplicativeSiteRelease
      rw [ite_eq_right hi]
      exact constantZero_law (Measure.pi (P i))
    have hmom (i : ι) (hi : active i) :
        MemLp (id : ℝ → ℝ) 2 (μ i) ∧
        (∫ x, x ∂μ i) = m i+s i*(θ-θ₀) ∧
        variance (id : ℝ → ℝ) (μ i) ≤ 1/(n i:ℝ)+2*(d i/((n i:ℝ)*(ε i)))^2 := by
      unfold μ federatedMultiplicativeSiteRelease
      rw [ite_eq_left hi]
      exact federatedSiteLaplaceRelease_moments (f i) (hf i) (hb i) (hn i) (d i) (ε i) (P i)
        (m i+s i*(θ-θ₀)) (hm i)
    have hμ (i : ι) : MemLp (id : ℝ → ℝ) 2 (μ i) := by
      by_cases hi : active i
      · exact (hmom i hi).1
      · rw [hlaw i hi]
        apply (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
        exact integrable_dirac (by simp)
    have hmean (i : ι) : (∫ x, x ∂μ i) = m' i+s' i*(θ-θ₀) := by
      by_cases hi : active i
      · simpa [m',s',hi] using (hmom i hi).2.1
      · simp [m',s',hi,hlaw i hi]
    have hvar (i : ι) : c i * variance (id : ℝ → ℝ) (μ i) ≤ 33 := by
      by_cases hi : active i
      · exact (mul_le_mul_of_nonneg_left (hmom i hi).2.2 (hc i)).trans
          (federatedMultiplicativeWeight_mul_laplace_variance (n i) (hn i) hi.1 (hd i))
      · rw [hlaw i hi, variance_dirac]
        norm_num
    have hC (i : ι) : MemLp (fun y : ι → ℝ => c i * s' i * (y i - m' i)) 2 (Measure.pi μ) :=
      (((hμ i).comp_measurePreserving (measurePreserving_eval μ i)).sub (memLp_const _)).const_mul _
    have hS : MemLp (fun y : ι → ℝ => ∑ i, c i * s' i * (y i - m' i)) 2 (Measure.pi μ) :=
      memLp_finsetSum _ (fun i _ => hC i)
    have hL : MemLp (fun y => federatedWeightedReadout c s' m' θ₀ y - θ) 2 (Measure.pi μ) := by
      have he : (fun y => federatedWeightedReadout c s' m' θ₀ y - θ) =
          (fun y : ι → ℝ => θ₀ + (∑ i, c i*s' i^2)⁻¹ * (∑ i, c i*s' i*(y i-m' i)) - θ) := by
        funext y
        simp only [federatedWeightedReadout, div_eq_mul_inv]
        ring
      rw [he]
      have hc₀ : MemLp (fun _ : ι → ℝ => θ₀) 2 (Measure.pi μ) := memLp_const θ₀
      have hcθ : MemLp (fun _ : ι → ℝ => θ) 2 (Measure.pi μ) := memLp_const θ
      have hs' : MemLp (fun y : ι → ℝ => (∑ i, c i*s' i^2)⁻¹ * (∑ i, c i*s' i*(y i-m' i)))
          2 (Measure.pi μ) := hS.const_mul _
      exact (hc₀.add hs').sub hcθ
    refine ⟨(memLp_two_iff_integrable_sq hL.aestronglyMeasurable).mp hL,?_⟩
    have hx := federatedWeightedReadout_risk μ c s' m' θ₀ θ 33 hc hμ hmean hvar (by rw [hB']; exact hB)
    rw [hB'] at hx
    change _ ≤ 33 * min (h^2) (1/B)
    rw [min_eq_right (le_of_not_ge hcenter), mul_one_div]
    exact hx

/-- The empirical positive fraction for a binary diagnostic record. -/
def diagnosticBitValue (b : Bool) : ℝ := if b then 1 else 0

theorem diagnosticBitValue_measurable : Measurable diagnosticBitValue := measurable_of_countable _

theorem diagnosticBitValue_mean (p : Icc (0:ℝ) 1) :
    (∫ b, diagnosticBitValue b ∂bernoulliMeasure true false p) = p.val := by
  rw [integral_bernoulliMeasure]
  simp [diagnosticBitValue, smul_eq_mul]

/-- The bounded common-mean model uses sensitivity `2/n` and pure budgets
at each site in the entire one-round report. -/
theorem federatedCommonMean_multiplicative_isApproxDP (n : ι → ℕ) (ε : ι → ℝ)
    (hn : ∀ i, 0 < n i) (hε : ∀ i, 0 ≤ ε i) (i : ι) :
    IsApproxDPKernel (federatedMultiplicativeReport (D := fun _ => Icc (-1:ℝ) 1) n ε
      (fun _ => 2) (fun _ => 1) (fun _ x => x.val) (fun _ => measurable_subtypeVal))
      (fun S T => Adjacent (S i) (T i) ∧ ∀ j, j ≠ i → S j = T j) (ε i) 0 := by
  apply federatedMultiplicativeReport_isApproxDP _ _ _ _ _ _ hn hε (fun _ => by norm_num) _ i
  intro _ x y
  rw [abs_le]
  exact ⟨by linarith only [x.property.1,y.property.2], by linarith only [x.property.2,y.property.1]⟩

/-- Full-interval multiplicative attainment in the bounded common-mean
experiment, for arbitrary independent bounded laws with the same mean. -/
theorem federatedCommonMean_multiplicative_upper (n : ι → ℕ) (ε : ι → ℝ)
    (hn : ∀ i, 0 < n i) (hε : ∀ i, 0 ≤ ε i) {h : ℝ} (hh : 0 ≤ h)
    (hB : 0 < ∑ i, federatedMultiplicativeWeight (n i) (ε i)) :
    ∃ g : (ι → ℝ) → ℝ, Measurable g ∧
      ∀ θ ∈ Icc (-h) h,
      ∀ (P : ∀ i, Fin (n i) → Measure (Icc (-1:ℝ) 1)) [∀ i j, IsProbabilityMeasure (P i j)],
        (∀ i j, ∫ x, x.val ∂(P i j) = θ) →
        Integrable (fun y => (g y-θ)^2) ((Measure.pi (fun i => Measure.pi (P i))).bind
          (federatedMultiplicativeReport n ε (fun _ => 2) (fun _ => 1) (fun _ x => x.val)
            (fun _ => measurable_subtypeVal))) ∧
        (∫ y, (g y-θ)^2 ∂((Measure.pi (fun i => Measure.pi (P i))).bind
          (federatedMultiplicativeReport n ε (fun _ => 2) (fun _ => 1) (fun _ x => x.val)
            (fun _ => measurable_subtypeVal)))) ≤
          33 * min (h^2) (1/∑ i, federatedMultiplicativeWeight (n i) (ε i)) := by
  obtain ⟨g,hgm,hg⟩ := federatedMultiplicativeReport_risk (D := fun _ => Icc (-1:ℝ) 1)
    n ε (fun _ => 2) (fun _ => 1) (fun _ => 0) (fun _ x => x.val) (fun _ => measurable_subtypeVal)
    hn hε (fun _ => by norm_num) (fun _ x => abs_le.mpr x.property) 0 h hh (by simpa using hB)
  refine ⟨g,hgm,?_⟩
  intro θ hθ P _ hmean
  have hθ' : θ ∈ Icc (0-h) (0+h) := by simpa using hθ
  simpa only [one_pow,mul_one] using hg θ hθ' P (by simpa using hmean)

/-- The binary diagnostic model uses sensitivity `1/n` with unchanged per
site privacy in the entire report. -/
theorem federatedPrevalence_multiplicative_isApproxDP (n : ι → ℕ) (ε : ι → ℝ)
    (p : ι → ℝ →ᵃ[ℝ] ℝ) (hn : ∀ i, 0 < n i) (hε : ∀ i, 0 ≤ ε i) (i : ι) :
    IsApproxDPKernel (federatedMultiplicativeReport (D := fun _ => Bool) n ε
      (fun _ => 1) (fun i => (p i).linear 1) (fun _ => diagnosticBitValue)
      (fun _ => diagnosticBitValue_measurable))
      (fun S T => Adjacent (S i) (T i) ∧ ∀ j, j ≠ i → S j = T j) (ε i) 0 := by
  apply federatedMultiplicativeReport_isApproxDP _ _ _ _ _ _ hn hε (fun _ => by norm_num) _ i
  intro _ x y
  cases x <;> cases y <;> norm_num [diagnosticBitValue]

private theorem prevalence_model_affine_eval (p : ℝ →ᵃ[ℝ] ℝ) (θ₀ θ : ℝ) :
    p θ = p θ₀ + p.linear 1*(θ-θ₀) := by
  have h := p.linearMap_vsub θ θ₀
  change p.linear (θ-θ₀) = p θ-p θ₀ at h
  have hlin : p.linear (θ-θ₀) = (θ-θ₀)*p.linear 1 := by
    nth_rw 1 [show θ-θ₀ = (θ-θ₀) • (1:ℝ) by simp]
    rw [LinearMap.map_smul, smul_eq_mul]
  rw [hlin] at h
  linarith only [h,show (θ-θ₀)*p.linear 1 = p.linear 1*(θ-θ₀) by ring]

/-- Full-interval multiplicative attainment for the positive-test experiment
with affine diagnostic probabilities. -/
theorem federatedPrevalence_multiplicative_upper (n : ι → ℕ) (ε : ι → ℝ)
    (p : ι → ℝ →ᵃ[ℝ] ℝ) (hn : ∀ i, 0 < n i) (hε : ∀ i, 0 ≤ ε i) (θ₀ : ℝ)
    {h : ℝ} (hh : 0 ≤ h)
    (hp : ∀ θ ∈ Icc (θ₀-h) (θ₀+h), ∀ i, p i θ ∈ Icc (0:ℝ) 1)
    (hB : 0 < ∑ i, federatedMultiplicativeWeight (n i) (ε i) * ((p i).linear 1)^2) :
    ∃ g : (ι → ℝ) → ℝ, Measurable g ∧
      ∀ θ (hθ : θ ∈ Icc (θ₀-h) (θ₀+h)),
        Integrable (fun y => (g y-θ)^2)
          ((Measure.pi (fun i => bernoulliSampleLaw (n i) ⟨p i θ, hp θ hθ i⟩)).bind
            (federatedMultiplicativeReport n ε (fun _ => 1) (fun i => (p i).linear 1)
              (fun _ => diagnosticBitValue) (fun _ => diagnosticBitValue_measurable))) ∧
        (∫ y, (g y-θ)^2 ∂((Measure.pi (fun i => bernoulliSampleLaw (n i) ⟨p i θ, hp θ hθ i⟩)).bind
          (federatedMultiplicativeReport n ε (fun _ => 1) (fun i => (p i).linear 1)
            (fun _ => diagnosticBitValue) (fun _ => diagnosticBitValue_measurable)))) ≤
          33 * min (h^2) (1 / ∑ i, federatedMultiplicativeWeight (n i) (ε i) * ((p i).linear 1)^2) := by
  obtain ⟨g,hgm,hg⟩ := federatedMultiplicativeReport_risk (D := fun _ => Bool)
    n ε (fun _ => 1) (fun i => (p i).linear 1) (fun i => p i θ₀) (fun _ => diagnosticBitValue)
    (fun _ => diagnosticBitValue_measurable) hn hε (fun _ => by norm_num)
    (fun _ b => by cases b <;> norm_num [diagnosticBitValue]) θ₀ h hh hB
  refine ⟨g,hgm,?_⟩
  intro θ hθ
  let q (i : ι) : Icc (0:ℝ) 1 := ⟨p i θ, hp θ hθ i⟩
  let P (i : ι) (_ : Fin (n i)) := bernoulliMeasure true false (q i)
  exact hg θ hθ P (fun i j => (diagnosticBitValue_mean (q i)).trans (prevalence_model_affine_eval (p i) θ₀ θ))

end Sites

end FormalDP
end
