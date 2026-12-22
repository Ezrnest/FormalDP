import FormalDP.Probability.WeakApproximation
import FormalDP.Privacy.ProfileTV
import FormalDP.PrivateStatistics.DPCountProfileLimit
import FormalDP.PrivateStatistics.DPConditionalCount
import FormalDP.Papers.PreciseEfficiency.Setup.DPGroupProfileLimit
/-!
# Bernoulli count lattices for the DP lower bound

Concrete attainable counts at every local input and every sample size.
Under the manuscript budget limits their scaled locations converge to the
input, and their exact replacement distances give the profile coefficients.
This supplies the geometric input to `lem:finite-window-count-transfer`.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal
namespace FormalDP

def dpBernoulliCanonicalCount
    (p₀ : Set.Ioo (0 : ℝ) 1) (τ : ℕ → ℝ) (x : ℝ) (n : ℕ) :
    DatasetCountProfile Bool n :=
  if h : 0 ≤ p₀.val + x / τ n ∧ p₀.val + x / τ n ≤ 1 then
    dpBernoulliScaledLatticeProfile p₀ τ x n h.1 h.2
  else dpBernoulliLatticeProfile p₀ n p₀.property.1.le p₀.property.2.le

theorem dpBernoulliCanonicalCount_eventually
    (p₀ : Set.Ioo (0 : ℝ) 1) (τ : ℕ → ℝ)
    (hτ : Tendsto τ atTop atTop) (x : ℝ) :
    ∀ᶠ n in atTop, ∃ hp hp1,
      dpBernoulliCanonicalCount p₀ τ x n =
        dpBernoulliScaledLatticeProfile p₀ τ x n hp hp1 := by
  have hp : Tendsto (fun n => p₀.val + x / τ n) atTop (𝓝 p₀.val) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds.add ((tendsto_inv_atTop_zero.comp hτ).const_mul x))
  have hi := hp.eventually (isOpen_Ioo.mem_nhds p₀.property)
  filter_upwards [hi] with n hn
  refine ⟨hn.1.le, hn.2.le, ?_⟩
  simp [dpBernoulliCanonicalCount, hn.1.le, hn.2.le]

theorem dpBernoulliCanonicalCount_state_tendsto
    (p₀ : Set.Ioo (0 : ℝ) 1) (ε δ : ℕ → ℝ)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (x : ℝ) :
    Tendsto (fun n => dpBernoulliScaledCount p₀
      (fun n => dpGamma (ε n) (δ n)) n
      (dpBernoulliCanonicalCount p₀ (fun n => dpTau n (ε n) (δ n)) x n))
      atTop (𝓝 x) := by
  have hγ := dpGamma_eventually_pos_of_dpTau_tendsto_atTop ε δ hε hδ hτ
  have hc := dpBernoulliCanonicalCount_eventually p₀ _ hτ x
  rw [tendsto_iff_dist_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hγ0 (Eventually.of_forall (fun _ => dist_nonneg))
  filter_upwards [hc, hγ, eventually_gt_atTop 0] with n hn hγn hn0
  obtain ⟨hp, hp1, heq⟩ := hn
  rw [heq, Real.dist_eq]
  exact dpBernoulliScaledCount_lattice_error hn0 rfl hγn hp hp1

theorem dpBernoulli_countRadius_mul_gamma_eq
    (p₀ γ : ℝ) (hγ : 0 ≤ γ) {n : ℕ}
    (c c' : DatasetCountProfile Bool n) :
    (Int.natAbs ((c.val true : ℤ) - c'.val true) : ℝ) * γ =
      |dpBernoulliScaledCount p₀ (fun _ => γ) n c -
        dpBernoulliScaledCount p₀ (fun _ => γ) n c'| := by
  have hcast : (Int.natAbs ((c.val true : ℤ) - c'.val true) : ℝ) =
      |(c.val true : ℝ) - c'.val true| := by
    rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  rw [hcast]
  dsimp [dpBernoulliScaledCount]
  rw [show γ * ((c.val true : ℝ) - n * p₀) - γ * ((c'.val true : ℝ) - n * p₀) =
    γ * ((c.val true : ℝ) - c'.val true) by ring, abs_mul, abs_of_nonneg hγ]
  ring

def dpBernoulliCanonicalRadius (p₀ : Set.Ioo (0 : ℝ) 1)
    (ε δ : ℕ → ℝ) (x y : ℝ) (n : ℕ) : ℕ :=
  Int.natAbs
    (((dpBernoulliCanonicalCount p₀ (fun n => dpTau n (ε n) (δ n)) x n).val true : ℤ) -
      (dpBernoulliCanonicalCount p₀ (fun n => dpTau n (ε n) (δ n)) y n).val true)

theorem dpBernoulliCanonicalRadius_mul_gamma_tendsto
    (p₀ : Set.Ioo (0 : ℝ) 1) (ε δ : ℕ → ℝ)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (x y : ℝ) :
    Tendsto (fun n => (dpBernoulliCanonicalRadius p₀ ε δ x y n : ℝ) *
      dpGamma (ε n) (δ n)) atTop (𝓝 (dist x y)) := by
  have hx := dpBernoulliCanonicalCount_state_tendsto p₀ ε δ hε hδ hγ0 hτ x
  have hy := dpBernoulliCanonicalCount_state_tendsto p₀ ε δ hε hδ hγ0 hτ y
  apply (hx.dist hy).congr'
  filter_upwards [] with n
  rw [Real.dist_eq]
  exact (dpBernoulli_countRadius_mul_gamma_eq p₀ (dpGamma (ε n) (δ n))
    (dpGamma_nonneg (hε n) (hδ n)) _ _).symm

theorem dpBernoulliCanonicalRadius_group_limits
    (p₀ : Set.Ioo (0 : ℝ) 1) (ε δ : ℕ → ℝ)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {κ : ℝ} (hk : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hκ0 : 0 ≤ κ) (x y : ℝ) :
    Tendsto (fun n => approxDPFactor (ε n) ^ dpBernoulliCanonicalRadius p₀ ε δ x y n)
      atTop (𝓝 (profileFactor κ (dist x y))) ∧
    Tendsto (fun n => approxDPDefect (δ n) * approxDPGeom (approxDPFactor (ε n))
      (dpBernoulliCanonicalRadius p₀ ε δ x y n))
      atTop (𝓝 (profileDefect κ (dist x y))) := by
  have he0 := ((dpGamma_tendsto_zero_iff_of_nonneg ε δ hε hδ).mp hγ0).1
  have hγ := dpGamma_eventually_ne_zero_of_dpTau_tendsto_atTop ε δ hε hδ hτ
  have hd := dpBernoulliCanonicalRadius_mul_gamma_tendsto p₀ ε δ hε hδ hγ0 hτ x y
  exact ⟨dpGroup_factor_tendsto ε δ _ he0 hk hγ hd,
    dpGroup_defect_tendsto ε δ _ hε hδ he0 hk hκ0 dist_nonneg hγ hd⟩

/-- A common conditional-count profile limit under the original DP budget
limits. The selected lattice laws and group coefficients are constructed,
rather than supplied as convergence hypotheses. -/
theorem exists_bernoulli_conditional_profile_kernel
    {Y : Type*} [MeasurableSpace Y] {d : ℕ}
    (p₀ : Set.Ioo (0 : ℝ) 1) (ε δ : ℕ → ℝ)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {κ : ℝ} (hk : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    {D : Set ℝ} (hD : D.Countable) (hDense : Dense D)
    (M : ∀ n : ℕ, Mechanism Bool Y n)
    (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (f : ℕ → Y → (Fin d → ℝ)) (hf : ∀ n, Measurable (f n)) :
    ∃ u : ℕ → ℕ, StrictMono u ∧
      ∃ K : ProfileKernel κ ℝ (OnePoint (Fin d → ℝ)),
        ∀ x : D, Tendsto
          ((fun n => conditionalCountLaw M f hf
            (fun x : D => dpBernoulliCanonicalCount p₀
              (fun n => dpTau n (ε n) (δ n)) x) x n) ∘ u)
          atTop (𝓝 (⟨K.kernel x, inferInstance⟩ : ProbabilityMeasure (OnePoint (Fin d → ℝ)))) := by
  have hγ := dpGamma_eventually_ne_zero_of_dpTau_tendsto_atTop ε δ hε hδ hτ
  have hκ0 : 0 ≤ κ := ge_of_tendsto hk (hγ.mono fun n hn =>
    dpKappa_nonneg_of_ne_zero (hε n) (hδ n) hn)
  have hκ1 : κ ≤ 1 := le_of_tendsto hk (hγ.mono fun n hn =>
    dpKappa_le_one_of_ne_zero (hε n) (hδ n) hn)
  let C : D → ∀ n : ℕ, DatasetCountProfile Bool n :=
    fun x => dpBernoulliCanonicalCount p₀ (fun n => dpTau n (ε n) (δ n)) x
  have hc : ∀ i j : D, Tendsto (fun n => recordContractionFactor (ε n) 1 ^
      Int.natAbs (((C i n).val true : ℤ) - (C j n).val true)) atTop
      (𝓝 (profileFactor κ (dist (i : ℝ) (j : ℝ)))) := by
    intro i j
    simpa only [recordContractionFactor_one, C, dpBernoulliCanonicalRadius] using
      (dpBernoulliCanonicalRadius_group_limits p₀ ε δ hε hδ hγ0 hτ hk hκ0 i j).1
  have hb : ∀ i j : D, Tendsto (fun n => recordContractionDefect (ε n) (δ n) 1
      (Int.natAbs (((C i n).val true : ℤ) - (C j n).val true))) atTop
      (𝓝 (profileDefect κ (dist (i : ℝ) (j : ℝ)))) := by
    intro i j
    simpa only [recordContractionDefect, mul_one, recordContractionFactor_one,
      approxDPGeom_eq_sum, approxDPDefect, C, dpBernoulliCanonicalRadius] using
      (dpBernoulliCanonicalRadius_group_limits p₀ ε δ hε hδ hγ0 hτ hk hκ0 i j).2
  obtain ⟨u, hu, law, hweak, K, hK⟩ :=
    exists_common_conditional_count_profile_subseq_dense_kernel hD hDense κ hκ0 hκ1
      M f hf C ε δ hM hε hδ hc hb
  refine ⟨u, hu, K, ?_⟩
  intro x
  have heq : law x = (⟨K.kernel x, inferInstance⟩ : ProbabilityMeasure (OnePoint (Fin d → ℝ))) :=
    Subtype.ext (hK x).symm
  simpa only [heq, C] using hweak x


set_option maxHeartbeats 800000 in
/-- The deterministic Bernoulli count profile limit converges on every real
input along a refinement of any prescribed subsequence. -/
theorem exists_bernoulli_conditional_profile_kernel_all_along
    {Y : Type*} [MeasurableSpace Y] {d : ℕ}
    (p₀ : Set.Ioo (0 : ℝ) 1) (ε δ : ℕ → ℝ)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {κ : ℝ} (hk : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    {D : Set ℝ} (hD : D.Countable) (hDense : Dense D)
    (M : ∀ n : ℕ, Mechanism Bool Y n)
    (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (f : ℕ → Y → (Fin d → ℝ)) (hf : ∀ n, Measurable (f n))
    (v : ℕ → ℕ) (hv : StrictMono v) :
    ∃ u : ℕ → ℕ, StrictMono u ∧
      ∃ K : ProfileKernel κ ℝ (OnePoint (Fin d → ℝ)),
        ∀ x : ℝ, Tendsto
          (fun n => conditionalCountLaw M f hf
            (fun x : ℝ => dpBernoulliCanonicalCount p₀
              (fun n => dpTau n (ε n) (δ n)) x) x (v (u n)))
          atTop (𝓝 (⟨K.kernel x, inferInstance⟩ : ProbabilityMeasure (OnePoint (Fin d → ℝ)))) := by
  have hκ0 : 0 ≤ κ := by
    have hγ := dpGamma_eventually_ne_zero_of_dpTau_tendsto_atTop ε δ hε hδ hτ
    exact ge_of_tendsto hk (hγ.mono fun n hn =>
      dpKappa_nonneg_of_ne_zero (hε n) (hδ n) hn)
  have hκ1 : κ ≤ 1 := by
    have hγ := dpGamma_eventually_ne_zero_of_dpTau_tendsto_atTop ε δ hε hδ hτ
    exact le_of_tendsto hk (hγ.mono fun n hn =>
      dpKappa_le_one_of_ne_zero (hε n) (hδ n) hn)
  let C : ℝ → ∀ n : ℕ, DatasetCountProfile Bool n :=
    fun x => dpBernoulliCanonicalCount p₀
      (fun n => dpTau n (ε n) (δ n)) x
  let CD : D → ∀ n : ℕ, DatasetCountProfile Bool n :=
    fun x => C (x : ℝ)
  let μ : D → ℕ → ProbabilityMeasure (OnePoint (Fin d → ℝ)) :=
    fun x n => conditionalCountLaw M f hf CD x (v n)
  let c : D → D → ℕ → ENNReal := fun i j n =>
    recordContractionFactor (ε (v n)) 1 ^
      Int.natAbs (((CD i (v n)).val true : ℤ) - (CD j (v n)).val true)
  let b : D → D → ℕ → ENNReal := fun i j n =>
    recordContractionDefect (ε (v n)) (δ (v n)) 1
      (Int.natAbs (((CD i (v n)).val true : ℤ) - (CD j (v n)).val true))
  letI : Countable D := hD
  let m : MetricSpace (OnePoint (Fin d → ℝ)) :=
    TopologicalSpace.metrizableSpaceMetric (OnePoint (Fin d → ℝ))
  let htop : (inferInstance : TopologicalSpace (OnePoint (Fin d → ℝ))) =
      @UniformSpace.toTopologicalSpace (OnePoint (Fin d → ℝ))
        (@PseudoMetricSpace.toUniformSpace (OnePoint (Fin d → ℝ)) m.toPseudoMetricSpace) := by
    rfl
  letI : MetricSpace (OnePoint (Fin d → ℝ)) := m.replaceTopology htop
  have hc : ∀ i j : D, Tendsto (c i j) atTop
      (𝓝 (profileFactor κ (dist (i : ℝ) (j : ℝ)))) := by
    intro i j
    have h := (dpBernoulliCanonicalRadius_group_limits p₀ ε δ hε hδ hγ0 hτ hk hκ0
      i j).1
    simpa only [recordContractionFactor_one, C, dpBernoulliCanonicalRadius,
      c, Function.comp_def] using h.comp hv.tendsto_atTop
  have hb : ∀ i j : D, Tendsto (b i j) atTop
      (𝓝 (profileDefect κ (dist (i : ℝ) (j : ℝ)))) := by
    intro i j
    have h := (dpBernoulliCanonicalRadius_group_limits p₀ ε δ hε hδ hγ0 hτ hk hκ0
      i j).2
    simpa only [recordContractionDefect, mul_one, recordContractionFactor_one,
      approxDPGeom_eq_sum, approxDPDefect, C, dpBernoulliCanonicalRadius,
      b, Function.comp_def] using h.comp hv.tendsto_atTop
  have hineq : ∀ i j, ∀ᶠ n in atTop,
      ∀ A : Set (OnePoint (Fin d → ℝ)), MeasurableSet A →
        (μ i n : Measure (OnePoint (Fin d → ℝ))) A ≤
          c i j n * (μ j n : Measure (OnePoint (Fin d → ℝ))) A + b i j n := by
    intro i j
    filter_upwards [] with n A hA
    have h := conditionalCountLaw_event_le_of_shortest
      (M := M) (f := f) (hf := hf) (C := CD) (ε := ε) (δ := δ)
      hM hε hδ i j (v n) A hA
    simpa [μ, c, b] using h
  obtain ⟨u, hu, law, hDweak, K, hK⟩ :=
    exists_common_profile_subseq_dense_kernel hD hDense κ hκ0 hκ1 μ c b hc hb hineq
  let P : ℝ → ℕ → ProbabilityMeasure (OnePoint (Fin d → ℝ)) :=
    fun x n => conditionalCountLaw M f hf C x (v (u n))
  let L : ℝ → ProbabilityMeasure (OnePoint (Fin d → ℝ)) :=
    fun x => ⟨K.kernel x, by infer_instance⟩
  have hL : Continuous L := by
    apply MeasureTheory.ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr
    intro F
    apply continuous_iff_continuousAt.mpr
    intro x
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have hbound (y : ℝ) :
        |(∫ z, F z ∂(L y : Measure (OnePoint (Fin d → ℝ)))) -
          ∫ z, F z ∂(L x : Measure (OnePoint (Fin d → ℝ)))| ≤
        (2 * ‖F‖) * (probabilityTV (L y : Measure (OnePoint (Fin d → ℝ)))
          (L x : Measure (OnePoint (Fin d → ℝ)))).toReal := by
      have h1 := integral_sub_le_probabilityTV_of_bounds
        (L y : Measure (OnePoint (Fin d → ℝ)))
        (L x : Measure (OnePoint (Fin d → ℝ))) F F.continuous.measurable
        (-‖F‖) ‖F‖
        (fun z => (abs_le.mp (F.norm_coe_le_norm z)).1)
        (fun z => (abs_le.mp (F.norm_coe_le_norm z)).2)
      have h2 := integral_sub_le_probabilityTV_of_bounds
        (L x : Measure (OnePoint (Fin d → ℝ)))
        (L y : Measure (OnePoint (Fin d → ℝ))) F F.continuous.measurable
        (-‖F‖) ‖F‖
        (fun z => (abs_le.mp (F.norm_coe_le_norm z)).1)
        (fun z => (abs_le.mp (F.norm_coe_le_norm z)).2)
      rw [probabilityTV_symm] at h2
      rw [abs_le]
      constructor <;> linarith
    have htv : Tendsto
        (fun y : ℝ => (probabilityTV (L y : Measure (OnePoint (Fin d → ℝ)))
          (L x : Measure (OnePoint (Fin d → ℝ)))).toReal) (𝓝 x) (𝓝 0) := by
      have hdist : Tendsto (fun y : ℝ => dist y x) (𝓝 x) (𝓝 0) := by
        simpa using (continuous_id.dist (continuous_const (y := x))).tendsto x
      have hΩ : Tendsto (fun y : ℝ => ENNReal.ofReal
          (dpProfileOmega κ (dist y x))) (𝓝 x) (𝓝 0) := by
        have hh := ((dpProfileOmega_continuous κ).tendsto 0).comp hdist
        simpa [Function.comp_def, dpProfileOmega, dpProfilePhi_zero] using
          ENNReal.tendsto_ofReal hh
      have htv_enn : Tendsto
          (fun y : ℝ => probabilityTV (L y : Measure (OnePoint (Fin d → ℝ)))
            (L x : Measure (OnePoint (Fin d → ℝ)))) (𝓝 x) (𝓝 0) := by
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le
          tendsto_const_nhds hΩ (fun _ => bot_le)
          (fun y => K.probabilityTV_le_profileOmega hκ0 hκ1 y x)
      have hfin : ∀ y, probabilityTV (L y : Measure (OnePoint (Fin d → ℝ)))
          (L x : Measure (OnePoint (Fin d → ℝ))) ≠ ∞ := by
        intro y
        exact ne_top_of_le_ne_top ENNReal.one_ne_top
          (probabilityTV_le_one _ _)
      exact (ENNReal.tendsto_toReal_zero_iff hfin).mpr htv_enn
    have hprod : Tendsto
        (fun y : ℝ => (2 * ‖F‖) *
          (probabilityTV (L y : Measure (OnePoint (Fin d → ℝ)))
            (L x : Measure (OnePoint (Fin d → ℝ)))).toReal)
        (𝓝 x) (𝓝 0) := by
      simpa using htv.const_mul (2 * ‖F‖)
    exact squeeze_zero' (Eventually.of_forall (fun y => abs_nonneg _))
      (Eventually.of_forall hbound) hprod
  have hweak : ∀ x : ℝ, x ∈ D →
      Tendsto (P x) atTop (𝓝 (L x)) := by
    intro x hx
    have heq : law (⟨x, hx⟩ : D) =
        (⟨K.kernel x, inferInstance⟩ : ProbabilityMeasure (OnePoint (Fin d → ℝ))) :=
      Subtype.ext (hK ⟨x, hx⟩).symm
    have h := hDweak ⟨x, hx⟩
    rw [heq] at h
    simpa [P, μ, CD, L, C, conditionalCountLaw, Function.comp_def] using h
  have hTV : ∀ x y : ℝ, limsup
      (fun n => probabilityTV (P x n : Measure (OnePoint (Fin d → ℝ)))
        (P y n : Measure (OnePoint (Fin d → ℝ)))) atTop ≤
      ENNReal.ofReal (dist x y) := by
    intro x y
    have hstate_x := (dpBernoulliCanonicalCount_state_tendsto
      p₀ ε δ hε hδ hγ0 hτ x).comp (hv.comp hu).tendsto_atTop
    have hstate_y := (dpBernoulliCanonicalCount_state_tendsto
      p₀ ε δ hε hδ hγ0 hτ y).comp (hv.comp hu).tendsto_atTop
    let sx : ℕ → ℝ := fun n => dpBernoulliScaledCount p₀
      (fun n => dpGamma (ε n) (δ n)) (v (u n)) (C x (v (u n)))
    let sy : ℕ → ℝ := fun n => dpBernoulliScaledCount p₀
      (fun n => dpGamma (ε n) (δ n)) (v (u n)) (C y (v (u n)))
    have hdist : Tendsto (fun n => |sx n - sy n|) atTop (𝓝 (dist x y)) := by
      have h := hstate_x.dist hstate_y
      simpa [sx, sy, Function.comp_def, Real.dist_eq] using h
    have hbound : ∀ n, probabilityTV (P x n : Measure (OnePoint (Fin d → ℝ)))
        (P y n : Measure (OnePoint (Fin d → ℝ))) ≤ ENNReal.ofReal (|sx n - sy n|) := by
      intro n
      let μx : ProbabilityMeasure (Fin d → ℝ) :=
        ⟨M (v (u n)) |>.countReadoutChannel (f (v (u n))) (hf (v (u n))) (C x (v (u n))),
          by infer_instance⟩
      let μy : ProbabilityMeasure (Fin d → ℝ) :=
        ⟨M (v (u n)) |>.countReadoutChannel (f (v (u n))) (hf (v (u n))) (C y (v (u n))),
          by infer_instance⟩
      have hmap : probabilityTV (onePointMap μx : Measure (OnePoint (Fin d → ℝ)))
          (onePointMap μy : Measure (OnePoint (Fin d → ℝ))) ≤
          probabilityTV (μx : Measure (Fin d → ℝ)) (μy : Measure (Fin d → ℝ)) := by
        exact probabilityTV_map_le (μx : Measure (Fin d → ℝ))
          (μy : Measure (Fin d → ℝ))
          (fun z : Fin d → ℝ => (z : OnePoint (Fin d → ℝ)))
          OnePoint.continuous_coe.measurable
      have hread := (M (v (u n))).countReadoutChannel_probabilityTV_toReal_le_scaled_distance
        (f (v (u n))) (hf (v (u n))) (p₀ := p₀.val)
        (ε := ε (v (u n))) (δ := δ (v (u n)))
        (hM (v (u n)))
        (hε (v (u n))) (hδ (v (u n)))
        (C x (v (u n))) (C y (v (u n)))
      have htopx : probabilityTV (μx : Measure (Fin d → ℝ))
          (μy : Measure (Fin d → ℝ)) ≠ ∞ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top
          (probabilityTV_le_one (μx : Measure (Fin d → ℝ)) (μy : Measure (Fin d → ℝ)))
      have htopmap : probabilityTV (onePointMap μx : Measure (OnePoint (Fin d → ℝ)))
          (onePointMap μy : Measure (OnePoint (Fin d → ℝ))) ≠ ∞ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top
          (probabilityTV_le_one _ _)
      have hread' : (probabilityTV (μx : Measure (Fin d → ℝ))
          (μy : Measure (Fin d → ℝ))).toReal ≤ |sx n - sy n| := by
        simpa [μx, μy, sx, sy, C, dpGamma_eq, dpBernoulliScaledCount] using hread
      have hmap' : (probabilityTV (onePointMap μx : Measure (OnePoint (Fin d → ℝ)))
          (onePointMap μy : Measure (OnePoint (Fin d → ℝ)))).toReal ≤ |sx n - sy n| := by
        have hmapreal := ENNReal.toReal_mono htopx hmap
        exact hmapreal.trans hread'
      change probabilityTV (onePointMap μx : Measure (OnePoint (Fin d → ℝ)))
          (onePointMap μy : Measure (OnePoint (Fin d → ℝ))) ≤ ENNReal.ofReal (|sx n - sy n|)
      apply (ENNReal.toReal_le_toReal htopmap ENNReal.ofReal_ne_top).mp
      rw [ENNReal.toReal_ofReal (abs_nonneg _)]
      exact hmap'
    have hlimsup_rhs : limsup (fun n => ENNReal.ofReal (|sx n - sy n|)) atTop =
        ENNReal.ofReal (dist x y) := by
      rw [← ENNReal.ofReal_limsup hdist.isCoboundedUnder_le hdist.isBoundedUnder_le]
      exact congrArg ENNReal.ofReal hdist.limsup_eq
    exact (Filter.limsup_le_limsup
      (Eventually.of_forall hbound)).trans_eq hlimsup_rhs
  have hall := probabilityMeasure_tendsto_of_dense_weak_fiber_extension
    (X := ℝ) (Z := OnePoint (Fin d → ℝ)) hDense P L hL hweak
      1 (by norm_num) (by simpa using hTV)
  refine ⟨u, hu, K, ?_⟩
  intro x
  have hx := hall x
  simpa [P, L, C, Function.comp_def] using hx



set_option maxHeartbeats 800000 in
/-- The deterministic Bernoulli count profile limit converges on every real
input along the single subsequence selected from a countable dense set. -/
theorem exists_bernoulli_conditional_profile_kernel_all
    {Y : Type*} [MeasurableSpace Y] {d : ℕ}
    (p₀ : Set.Ioo (0 : ℝ) 1) (ε δ : ℕ → ℝ)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {κ : ℝ} (hk : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    {D : Set ℝ} (hD : D.Countable) (hDense : Dense D)
    (M : ∀ n : ℕ, Mechanism Bool Y n)
    (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (f : ℕ → Y → (Fin d → ℝ)) (hf : ∀ n, Measurable (f n)) :
    ∃ u : ℕ → ℕ, StrictMono u ∧
      ∃ K : ProfileKernel κ ℝ (OnePoint (Fin d → ℝ)),
        ∀ x : ℝ, Tendsto
          ((fun n => conditionalCountLaw M f hf
            (fun x : ℝ => dpBernoulliCanonicalCount p₀
              (fun n => dpTau n (ε n) (δ n)) x) x n) ∘ u)
          atTop (𝓝 (⟨K.kernel x, inferInstance⟩ : ProbabilityMeasure (OnePoint (Fin d → ℝ)))) := by
  simpa only [Function.comp_def, id_eq] using
    exists_bernoulli_conditional_profile_kernel_all_along p₀ ε δ hε hδ hγ0 hτ hk
      hD hDense M hM f hf id strictMono_id

end FormalDP
