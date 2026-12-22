import FormalDP.Papers.FiniteSample.VectorMean
import FormalDP.Statistics.Decision.Risk
import FormalDP.Privacy.ApproximateDP
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Data.Finset.Sort
import Mathlib.Probability.Moments.Variance

/-! Finite-sample releases for bounded vector means. -/

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace FormalDP

variable {X : Type*} [MeasurableSpace X] {d n : ℕ}

/-- The arithmetic vector mean, interpreted as zero on an empty sample. -/
def boundedVectorMean (f : X → E d) (n : ℕ) (S : Dataset X n) : E d :=
  (n : ℝ)⁻¹ • ∑ i, f (S i)

theorem boundedVectorMean_measurable (f : X → E d) (hf : Measurable f) (n : ℕ) :
    Measurable (boundedVectorMean f n) := by
  unfold boundedVectorMean
  exact measurable_const.smul (Finset.measurable_fun_sum _ fun i _ => hf.comp (measurable_pi_apply i))

/-- The complete output law is a Markov kernel of the arithmetic empirical
mean, on every database, including inputs of zero statistical probability. -/
def IsVectorEmpiricalMeanRelease {Y : Type*} [MeasurableSpace Y]
    (f : X → E d) (M : Mechanism X Y n) : Prop :=
  ∃ K : Kernel (E d) Y, IsMarkovKernel K ∧ ∀ S, M.kernel S = K (boundedVectorMean f n S)

/-- The minimax class restricted to mechanisms using only the empirical mean. -/
def vectorEmpiricalMeanMinimaxRisk (f : X → E d) (n : ℕ) (ε δ : ℝ) : ℝ≥0∞ :=
  constrainedMinimaxRisk (fun P : ProbabilityMeasure X => (P : Measure X))
    (fun P => ∫ x, f x ∂(P : Measure X)) n
    (fun M => IsApproxDP M ε δ ∧ IsVectorEmpiricalMeanRelease f M)
    (ContinuousLinearMap.id ℝ (E d)) Set.univ

/-- Restricting the mechanism to its empirical mean cannot decrease minimax risk. -/
theorem vectorMeanMinimaxRisk_le_empiricalMean (f : X → E d) (n : ℕ) (ε δ : ℝ) :
    vectorMeanMinimaxRisk f n ε δ ≤ vectorEmpiricalMeanMinimaxRisk f n ε δ := by
  unfold vectorMeanMinimaxRisk approxDPMinimaxRisk vectorEmpiricalMeanMinimaxRisk
    constrainedMinimaxRisk
  exact le_iInf fun M => iInf_le_of_le ⟨M.val, M.property.1⟩ le_rfl

/-- A private empirical-mean mechanism with uniform risk controls the
restricted minimax risk. -/
theorem vectorEmpiricalMeanMinimaxRisk_le_release (f : X → E d) (M : Mechanism X (E d) n)
    {ε δ : ℝ} (hM : IsApproxDP M ε δ) (hfM : IsVectorEmpiricalMeanRelease f M) (b : ℝ≥0∞)
    (hb : ∀ P : ProbabilityMeasure X,
      mechanismRisk M (iidLaw (P : Measure X) n)
        (fun z => ENNReal.ofReal (‖z - ∫ x, f x ∂(P : Measure X)‖ ^ 2)) ≤ b) :
    vectorEmpiricalMeanMinimaxRisk f n ε δ ≤ b := by
  unfold vectorEmpiricalMeanMinimaxRisk
  refine (constrainedMinimaxRisk_le _ _ n _ M ⟨hM, hfM⟩ _ _).trans ?_
  apply iSup_le
  intro P
  unfold iidQuadraticRisk quadraticRisk
  rw [show quadraticLoss (ContinuousLinearMap.id ℝ (E d))
    (∫ x, f x ∂((P.val : ProbabilityMeasure X) : Measure X)) =
      (fun z => ENNReal.ofReal (‖z - ∫ x, f x ∂(P.val : Measure X)‖ ^ 2)) by
        funext z
        simp [quadraticLoss]]
  exact hb P.val

/-- A constant zero output is an empirical-mean-only mechanism and attains
the radius cap for that class. -/
theorem vectorEmpiricalMeanMinimaxRisk_le_radius (f : X → E d) {r ε δ : ℝ}
    (hr : 0 ≤ r) (hf : ∀ x, ‖f x‖ ≤ r) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    vectorEmpiricalMeanMinimaxRisk f n ε δ ≤ ENNReal.ofReal (r ^ 2) := by
  apply vectorEmpiricalMeanMinimaxRisk_le_release f
    (Mechanism.deterministic (fun _ : Dataset X n => 0) measurable_const)
    (isApproxDP_constant 0 ε δ hε hδ)
  · exact ⟨Kernel.const _ (Measure.dirac 0), inferInstance, fun S => rfl⟩
  · intro P
    rw [mechanismRisk_deterministic _ measurable_const _ _ (by fun_prop)]
    simp only [lintegral_const, measure_univ, mul_one, zero_sub, norm_neg]
    apply ENNReal.ofReal_le_ofReal
    have hm : ‖∫ x, f x ∂(P : Measure X)‖ ≤ r := by
      simpa using norm_integral_le_of_norm_le_const (μ := (P : Measure X)) (ae_of_all _ hf)
    exact (sq_le_sq₀ (norm_nonneg _) hr).2 hm

omit [MeasurableSpace X] in
private theorem boundedVectorMean_apply (f : X → E d) (S : Dataset X n) (j : Fin d) :
    boundedVectorMean f n S j = (n : ℝ)⁻¹ * ∑ i, f (S i) j := by
  have hz := map_sum (EuclideanSpace.proj (𝕜 := ℝ) j) (fun i => f (S i)) Finset.univ
  change (∑ i, f (S i)) j = ∑ i, f (S i) j at hz
  rw [boundedVectorMean, PiLp.smul_apply, smul_eq_mul, hz]

omit [MeasurableSpace X] in
private theorem boundedVectorMean_norm_le (f : X → E d) {B : ℝ} (hB : 0 ≤ B)
    (hfB : ∀ x, ‖f x‖ ≤ B) (S : Dataset X n) :
    ‖boundedVectorMean f n S‖ ≤ B := by
  rw [boundedVectorMean, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ (n : ℝ)⁻¹ * ∑ i, ‖f (S i)‖ := mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (n : ℝ)⁻¹ * ∑ _ : Fin n, B :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hfB (S i)) (by positivity)
    _ ≤ B := by
      by_cases hn : n = 0
      · simp [hn, hB]
      · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
        simp [hn']

omit [MeasurableSpace X] in
theorem boundedVectorMean_sensitivity (f : X → E d) {B : ℝ} (hfB : ∀ x, ‖f x‖ ≤ B)
    {S T : Dataset X n} (hST : Adjacent S T) :
    ‖boundedVectorMean f n S - boundedVectorMean f n T‖ ≤ 2 * B / n := by
  obtain ⟨i, _, hrest⟩ := hST
  have hsum : (∑ j, f (S j)) - (∑ j, f (T j)) = f (S i) - f (T i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_eq_single i (fun j _ hj => by rw [hrest j hj, sub_self]) (by simp)
  rw [boundedVectorMean, boundedVectorMean, ← smul_sub, hsum, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [div_eq_mul_inv, mul_comm (2 * B)]
  exact mul_le_mul_of_nonneg_left
    ((norm_sub_le _ _).trans (by linarith [hfB (S i), hfB (T i)])) (by positivity)

/-- The bounded Euclidean mean has squared sampling risk at most B²/n. -/
theorem boundedVectorMean_sampling (f : X → E d) (hf : Measurable f) {B : ℝ}
    (hB : 0 ≤ B) (hfB : ∀ x, ‖f x‖ ≤ B) (P : Measure X) [IsProbabilityMeasure P]
    (hn : 0 < n) :
    (∫⁻ S : Dataset X n, ENNReal.ofReal (‖boundedVectorMean f n S - ∫ x, f x ∂P‖ ^ 2)
      ∂iidLaw P n) ≤ ENNReal.ofReal (B ^ 2 / n) := by
  let m := ∫ x, f x ∂P
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hmem : MemLp f 2 P := MemLp.of_bound hf.aestronglyMeasurable B
    (Filter.Eventually.of_forall hfB)
  have hi : Integrable f P := hmem.integrable (by norm_num)
  have hmB : ‖m‖ ≤ B := by
    refine norm_integral_le_integral_norm f |>.trans ?_
    exact (integral_mono hi.norm (integrable_const _) hfB).trans_eq (by simp)
  have hw (j : Fin d) : Measurable (fun x => f x j) :=
    (EuclideanSpace.proj j).continuous.measurable.comp hf
  have hwB (j : Fin d) (x : X) : ‖f x j‖ ≤ B := by
    exact (PiLp.norm_apply_le (f x) j).trans (hfB x)
  have hj (j : Fin d) : MemLp (fun x => f x j) 2 P :=
    MemLp.of_bound (hw j).aestronglyMeasurable B (Filter.Eventually.of_forall (hwB j))
  have hcoef (j : Fin d) : (∫ x, f x j ∂P) = m j :=
    (EuclideanSpace.proj j).integral_comp_comm hi
  have hmeas := boundedVectorMean_measurable f hf n
  have hmeasj (j : Fin d) : Measurable (fun S : Dataset X n => boundedVectorMean f n S j) :=
    (EuclideanSpace.proj j).continuous.measurable.comp hmeas
  have hmean (j : Fin d) : (∫ S : Dataset X n, boundedVectorMean f n S j ∂iidLaw P n) = m j := by
    simp_rw [boundedVectorMean_apply]
    rw [integral_const_mul, integral_finsetSum]
    · have he (i : Fin n) : (∫ S : Dataset X n, f (S i) j ∂iidLaw P n) =
          ∫ x, f x j ∂P := by
        have hmap := iidLaw_coordinate P i
        have he' := integral_map (μ := iidLaw P n) (φ := fun S : Dataset X n => S i)
          (f := fun x => f x j) (measurable_pi_apply i).aemeasurable (hw j).aestronglyMeasurable
        rw [hmap] at he'
        exact he'.symm
      simp [he, hcoef j, hn']
    · intro i _
      exact ((hj j).comp_measurePreserving (measurePreserving_eval _ i)).integrable (by norm_num)
  have hvar (j : Fin d) :
      (∫ S : Dataset X n, (boundedVectorMean f n S j - m j) ^ 2 ∂iidLaw P n) =
        (n : ℝ)⁻¹ * variance (fun x => f x j) P := by
    rw [← hmean j, ← variance_eq_integral (hmeasj j).aemeasurable]
    have he : (fun S : Dataset X n => boundedVectorMean f n S j) =
        (n : ℝ)⁻¹ • (∑ i : Fin n, fun S : Dataset X n => f (S i) j) := by
      funext S
      simp [boundedVectorMean_apply, Finset.sum_apply, smul_eq_mul]
    rw [he, variance_smul]
    change ((n : ℝ)⁻¹)^2 * variance _ (Measure.pi fun _ : Fin n => P) = _
    rw [variance_sum_pi (X := fun _ (x : X) => f x j) (fun _ => hj j)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hz (j : Fin d) : Integrable (fun S : Dataset X n =>
      (boundedVectorMean f n S j - m j) ^ 2) (iidLaw P n) := by
    apply (integrable_const (4 * B ^ 2 : ℝ)).mono'
      (((hmeasj j).sub measurable_const).pow_const 2).aestronglyMeasurable
    filter_upwards [] with S
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have ht : |boundedVectorMean f n S j - m j| ≤ 2 * B := by
      have h₁ := PiLp.norm_apply_le (boundedVectorMean f n S) j
      have h₂ := PiLp.norm_apply_le m j
      exact (abs_sub _ _).trans (by
        rw [← Real.norm_eq_abs, ← Real.norm_eq_abs]
        linarith [boundedVectorMean_norm_le f hB hfB S])
    nlinarith [sq_abs (boundedVectorMean f n S j - m j), abs_nonneg (boundedVectorMean f n S j - m j)]
  have hx (j : Fin d) : Integrable (fun x => (f x j) ^ 2) P := (hj j).integrable_sq
  have hcoords (S : Dataset X n) :
      ‖boundedVectorMean f n S - m‖ ^ 2 = ∑ j, (boundedVectorMean f n S j - m j) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  have hI : Integrable (fun S : Dataset X n => ‖boundedVectorMean f n S - m‖ ^ 2)
      (iidLaw P n) := by
    simp_rw [hcoords]
    exact integrable_finsetSum _ fun j _ => hz j
  change (∫⁻ S : Dataset X n, ENNReal.ofReal (‖boundedVectorMean f n S - m‖ ^ 2)
      ∂iidLaw P n) ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  simp_rw [hcoords]
  rw [integral_finsetSum _ (fun j _ => hz j)]
  simp_rw [hvar]
  rw [← Finset.mul_sum, div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ j : Fin d, ∫ x, (f x j)^2 ∂P :=
      Finset.sum_le_sum fun j _ => variance_le_expectation_sq (hw j).aestronglyMeasurable
    _ = ∫ x, ‖f x‖ ^ 2 ∂P := by
      simp_rw [EuclideanSpace.real_norm_sq_eq]
      exact (integral_finsetSum _ (fun j _ => hx j)).symm
    _ ≤ B ^ 2 := by
      simpa using integral_mono (show Integrable (fun x => ‖f x‖ ^ 2) P from hmem.norm.integrable_sq)
        (integrable_const (B ^ 2)) (fun x => by nlinarith [norm_nonneg (f x), hfB x])


/-- A uniformly shifted cyclic block selects distinct sample indices. -/
private def vectorCyclicIndices {k n : ℕ} [NeZero n] (hk : k ≤ n) (s : Fin n) :
    Fin k ↪ Fin n :=
  (Fin.castLEEmb hk).trans (Equiv.addLeft s).toEmbedding

private theorem vectorCyclicIndices_event {k n : ℕ} [NeZero n] (hk : k ≤ n) (i : Fin n) :
    {s : Fin n | i ∈ Set.range (vectorCyclicIndices hk s)} =
      Set.range (fun j : Fin k => i - Fin.castLE hk j) := by
  ext s
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨j, ?_⟩
    change s + Fin.castLE hk j = i at hj
    exact sub_eq_iff_eq_add.mpr hj.symm
  · rintro ⟨j, hj⟩
    refine ⟨j, ?_⟩
    change s + Fin.castLE hk j = i
    exact (sub_eq_iff_eq_add.mp hj).symm

private theorem vectorUniformStart_measure_selected {k n : ℕ} [NeZero n] [Nonempty (Fin n)]
    (hk : k ≤ n) (i : Fin n) :
    (PMF.uniformOfFintype (Fin n)).toMeasure
        {s : Fin n | i ∈ Set.range (vectorCyclicIndices hk s)} =
      (k : ℝ≥0∞) / n := by
  classical
  rw [vectorCyclicIndices_event hk i, PMF.toMeasure_uniformOfFintype_apply _ (Set.toFinite _).measurableSet]
  let e : Fin k ↪ Fin n := ⟨fun j => i - Fin.castLE hk j, fun a b h =>
    Fin.castLE_injective hk (by simpa using congrArg (fun x : Fin n => i - x) h)⟩
  rw [show Fintype.card (Set.range fun j : Fin k => i - Fin.castLE hk j) = k by
    calc
      _ = Fintype.card (Fin k) := Fintype.card_range e
      _ = k := Fintype.card_fin k, Fintype.card_fin]

def vectorSubsetFamily (k n : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.powersetCard k

def vectorSubsampleSubset (k n : ℕ) :
    Fin (n.choose k) ≃ ↥(vectorSubsetFamily k n) :=
  (Fintype.equivFinOfCardEq (by simp [vectorSubsetFamily])).symm

def vectorUniformSubsetIndices (k n : ℕ) (s : Fin (n.choose k)) :
    Fin k ↪ Fin n :=
  ((vectorSubsampleSubset k n s).val.orderEmbOfFin
    (Finset.mem_powersetCard.mp (vectorSubsampleSubset k n s).property).2).toEmbedding

private theorem vectorUniformSubsetIndices_range (k n : ℕ) (s : Fin (n.choose k)) :
    Set.range (vectorUniformSubsetIndices k n s) = ↑(vectorSubsampleSubset k n s).val :=
  Finset.range_orderEmbOfFin _ _

/-- Uniform choice of one of all the fixed-cardinality subsets. -/
def vectorUniformSubsetLaw {k n : ℕ} (hk : k ≤ n) : Measure (Fin (n.choose k)) :=
  letI : Nonempty (Fin (n.choose k)) := ⟨⟨0, Nat.choose_pos hk⟩⟩
  (PMF.uniformOfFintype (Fin (n.choose k))).toMeasure

instance vectorUniformSubsetLaw_isProbability {k n : ℕ} (hk : k ≤ n) :
    IsProbabilityMeasure (vectorUniformSubsetLaw hk) := by
  unfold vectorUniformSubsetLaw
  infer_instance

private theorem vectorUniformSubset_selected_card {k n : ℕ} (i : Fin n) (hk : 0 < k) :
    Fintype.card {s : Fin (n.choose k) | i ∈ Set.range (vectorUniformSubsetIndices k n s)} =
      (n - 1).choose (k - 1) := by
  classical
  let selected := (vectorSubsetFamily k n).filter (fun s => i ∈ s)
  let bad := {s : Fin (n.choose k) | i ∈ Set.range (vectorUniformSubsetIndices k n s)}
  have he (s : Fin (n.choose k)) : s ∈ bad ↔ i ∈ (vectorSubsampleSubset k n s).val := by
    change i ∈ Set.range (vectorUniformSubsetIndices k n s) ↔ _
    rw [vectorUniformSubsetIndices_range]
    rfl
  let e : ↥bad ≃ ↥selected :=
    { toFun := fun s => ⟨(vectorSubsampleSubset k n s.val).val,
        Finset.mem_filter.mpr ⟨(vectorSubsampleSubset k n s.val).property, (he s.val).mp s.property⟩⟩
      invFun := fun s =>
        let sub : ↥(vectorSubsetFamily k n) := ⟨s.val, (Finset.mem_filter.mp s.property).1⟩
        ⟨(vectorSubsampleSubset k n).symm sub, (he _).mpr (by
          rw [Equiv.apply_symm_apply]
          exact (Finset.mem_filter.mp s.property).2)⟩
      left_inv := by intro s; apply Subtype.ext; simp
      right_inv := by intro s; apply Subtype.ext; simp }
  rw [Fintype.card_congr e, Fintype.card_coe]
  change selected.card = _
  have hset : selected = (Finset.univ.powersetCard k).filter (fun s => {i} ⊆ s) := by
    ext s
    simp [selected, vectorSubsetFamily]
  rw [hset, Finset.card_filter_powersetCard_subset {i} Finset.univ k (Finset.subset_univ _)
    (by simpa only [Finset.card_singleton] using (Nat.succ_le_iff.mpr hk)), Finset.card_univ, Fintype.card_fin, Finset.card_singleton]

theorem vectorUniformSubsetLaw_measure_selected {k n : ℕ} (hk : k ≤ n) (i : Fin n) :
    vectorUniformSubsetLaw hk {s | i ∈ Set.range (vectorUniformSubsetIndices k n s)} =
      (k : ℝ≥0∞) / n := by
  classical
  have hn : 0 < n := Fin.pos i
  by_cases hk0 : 0 < k
  · letI : Nonempty (Fin (n.choose k)) := ⟨⟨0, Nat.choose_pos hk⟩⟩
    unfold vectorUniformSubsetLaw
    rw [PMF.toMeasure_uniformOfFintype_apply _ (Set.toFinite _).measurableSet,
      vectorUniformSubset_selected_card i hk0, Fintype.card_fin]
    apply (ENNReal.div_eq_div_iff
      (by exact_mod_cast hn.ne') (ENNReal.natCast_ne_top n)
      (by exact_mod_cast (Nat.choose_pos hk).ne') (ENNReal.natCast_ne_top (n.choose k))).2
    exact_mod_cast (show n * (n - 1).choose (k - 1) = n.choose k * k by
      have h := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
      rwa [Nat.sub_add_cancel hn, Nat.sub_add_cancel hk0] at h)
  · have he : k = 0 := by omega
    subst k
    simp

private def vectorIndexedStatistic {k n d : ℕ} {J : Type*} [MeasurableSpace J]
    (indices : J → Fin k ↪ Fin n) (f : X → E d)
    (t : Dataset X n × J) : E d :=
  boundedVectorMean f k (t.1 ∘ indices t.2)

private theorem vectorIndexedStatistic_measurable {k n d : ℕ} {J : Type*} [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J]
    (indices : J → Fin k ↪ Fin n)
    (f : X → E d) (hf : Measurable f) : Measurable (vectorIndexedStatistic indices f) := by
  apply measurable_from_prod_countable_left
  intro s
  exact (boundedVectorMean_measurable f hf k).comp
    (measurable_pi_lambda _ fun j => measurable_pi_apply (indices s j))

private def vectorIndexedSubsampleRelease {k n d : ℕ} {J : Type*} [MeasurableSpace J]
    [Countable J] [MeasurableSingletonClass J]
    (indices : J → Fin k ↪ Fin n) (π : Measure J) [IsProbabilityMeasure π]
    (f : X → E d) (hf : Measurable f) : Mechanism X (E d) n where
  kernel := averagedKernel (Kernel.deterministic (vectorIndexedStatistic indices f)
    (vectorIndexedStatistic_measurable indices f hf)) π
  markov := inferInstance

private theorem vectorIndexedSubsampleRelease_apply {k n d : ℕ} {J : Type*} [MeasurableSpace J]
    [Countable J] [MeasurableSingletonClass J]
    (indices : J → Fin k ↪ Fin n) (π : Measure J) [IsProbabilityMeasure π]
    (f : X → E d) (hf : Measurable f) (S : Dataset X n) :
    (vectorIndexedSubsampleRelease indices π f hf).kernel S =
      π.map (fun s => vectorIndexedStatistic indices f (S, s)) := by
  rw [vectorIndexedSubsampleRelease, averagedKernel_apply]
  have hK : (Kernel.deterministic (vectorIndexedStatistic indices f)
      (vectorIndexedStatistic_measurable indices f hf)).comap (fun s => (S, s)) (by fun_prop) =
      Kernel.deterministic (fun s => vectorIndexedStatistic indices f (S, s)) (measurable_of_countable _) := by
    ext s A hA
    simp only [Kernel.comap_apply, Kernel.deterministic_apply]
  rw [hK, Measure.deterministic_comp_eq_map]

private theorem vectorIndexedSubsampleRelease_isApproxDP {k n d : ℕ} {J : Type*} [MeasurableSpace J]
    [Countable J] [MeasurableSingletonClass J]
    (indices : J → Fin k ↪ Fin n) (π : Measure J) [IsProbabilityMeasure π]
    (f : X → E d) (hf : Measurable f) {δ : ℝ}
    (hδ : ∀ i, π {s | i ∈ Set.range (indices s)} ≤ ENNReal.ofReal δ) :
    IsApproxDP (vectorIndexedSubsampleRelease indices π f hf) 0 δ := by
  classical
  intro S T hST A hA
  obtain ⟨i, _, hrest⟩ := hST
  let bad := {s : J | i ∈ Set.range (indices s)}
  rw [vectorIndexedSubsampleRelease_apply, vectorIndexedSubsampleRelease_apply,
    Measure.map_apply (measurable_of_countable _) hA, Measure.map_apply (measurable_of_countable _) hA]
  change π ((fun s => vectorIndexedStatistic indices f (S, s)) ⁻¹' A) ≤
    approxDPFactor 0 * π ((fun s => vectorIndexedStatistic indices f (T, s)) ⁻¹' A) + approxDPDefect δ
  have hsub :
      (fun s => vectorIndexedStatistic indices f (S, s)) ⁻¹' A ⊆
      ((fun s => vectorIndexedStatistic indices f (T, s)) ⁻¹' A) ∪ bad := by
    intro s hs
    by_cases hb : s ∈ bad
    · exact Or.inr hb
    · left
      have he : S ∘ indices s = T ∘ indices s := by
        funext j
        exact hrest _ fun h => hb ⟨j, h⟩
      change boundedVectorMean f k (S ∘ indices s) ∈ A at hs
      change boundedVectorMean f k (T ∘ indices s) ∈ A
      simpa only [he] using hs
  have hbad : π bad ≤ ENNReal.ofReal δ := hδ i
  simp only [approxDPFactor, Real.exp_zero, ENNReal.ofReal_one, one_mul, approxDPDefect]
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add_right hbad _))

theorem iidLaw_vectorSubsampleIndices {k n : ℕ}
    (P : Measure X) [IsProbabilityMeasure P] (indices : Fin k ↪ Fin n) :
    (iidLaw P n).map (fun S => S ∘ indices) = iidLaw P k := by
  change (iidLaw P n).map (fun (S : Dataset X n) (i : Fin k) =>
    S (indices i)) = iidLaw P k
  apply iidLaw_of_independent (iidLaw P n) P (n := k)
    (fun (i : Fin k) (S : Dataset X n) => S (indices i))
  · intro i
    exact (measurable_pi_apply _).aemeasurable
  · exact (iidLaw_independent P n).precomp (indices).injective
  · intro i
    exact iidLaw_coordinate P _

private theorem vectorLoss_measurable (m : E d) :
    Measurable (fun z : E d => ENNReal.ofReal (‖z - m‖ ^ 2)) := by fun_prop

private theorem vectorIndexedSubsampleRelease_risk_le {k n d : ℕ} {J : Type*}
    [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J]
    (indices : J → Fin k ↪ Fin n) (π : Measure J) [IsProbabilityMeasure π] (f : X → E d) (hf : Measurable f) {B : ℝ}
    (hB : 0 ≤ B) (hfB : ∀ x, ‖f x‖ ≤ B) (P : Measure X) [IsProbabilityMeasure P] :
    mechanismRisk (vectorIndexedSubsampleRelease indices π f hf) (iidLaw P n)
      (fun z => ENNReal.ofReal (‖z - ∫ x, f x ∂P‖ ^ 2)) ≤
      ENNReal.ofReal (if k = 0 then B^2 else B^2 / k) := by
  let m := ∫ x, f x ∂P
  rw [mechanismRisk_iidOutputLaw _ _ _ (vectorLoss_measurable m)]
  unfold iidOutputLaw vectorIndexedSubsampleRelease
  rw [averagedKernel_measure_comp, Measure.deterministic_comp_eq_map,
    lintegral_map (vectorLoss_measurable m) (vectorIndexedStatistic_measurable indices f hf)]
  have hcy : Measurable (fun a => ENNReal.ofReal (‖vectorIndexedStatistic indices f a - m‖ ^ 2)) :=
    (vectorLoss_measurable m).comp (vectorIndexedStatistic_measurable indices f hf)
  rw [lintegral_prod_symm _ hcy.aemeasurable]
  let C := ENNReal.ofReal (if k = 0 then B ^ 2 else B ^ 2 / k)
  refine (show _ ≤ ∫⁻ _ : J, C ∂π from
    lintegral_mono fun s => ?_).trans (by simp [C])
  change (∫⁻ S, ENNReal.ofReal (‖boundedVectorMean f k (S ∘ indices s) - m‖ ^ 2)
      ∂iidLaw P n) ≤ ENNReal.ofReal (if k = 0 then B ^ 2 else B ^ 2 / k)
  have hZ : Measurable (fun R : Dataset X k =>
      ENNReal.ofReal (‖boundedVectorMean f k R - m‖ ^ 2)) :=
    (vectorLoss_measurable m).comp (boundedVectorMean_measurable f hf k)
  rw [← lintegral_map (μ := iidLaw P n) hZ
    (show Measurable (fun S : Dataset X n => S ∘ indices s) by fun_prop),
    iidLaw_vectorSubsampleIndices]
  by_cases hk0 : k = 0
  · subst k
    simp only [boundedVectorMean, Nat.cast_zero, inv_zero, zero_smul, zero_sub, norm_neg,
      lintegral_const, measure_univ, mul_one, if_pos]
    apply ENNReal.ofReal_le_ofReal
    have hmem : MemLp f 2 P := MemLp.of_bound hf.aestronglyMeasurable B
      (Filter.Eventually.of_forall hfB)
    have hmB : ‖m‖ ≤ B := (norm_integral_le_integral_norm f).trans
      ((integral_mono (hmem.integrable (by norm_num)).norm (integrable_const _) hfB).trans_eq (by simp))
    nlinarith [norm_nonneg m]
  · simp only [hk0, if_false]
    exact boundedVectorMean_sampling f hf hB hfB P (Nat.pos_of_ne_zero hk0)

/-- Sample a uniform starting index and report the mean of the corresponding
cyclic block, or zero when its length is zero. -/
def vectorCyclicSubsampleRelease {k n d : ℕ} [NeZero n] [Nonempty (Fin n)]
    (hk : k ≤ n) (f : X → E d) (hf : Measurable f) : Mechanism X (E d) n :=
  vectorIndexedSubsampleRelease (vectorCyclicIndices hk)
    (PMF.uniformOfFintype (Fin n)).toMeasure f hf

/-- Replacement privacy follows from the exact inclusion probability of a
cyclic block sampled at a uniform starting index. -/
theorem vectorCyclicSubsampleRelease_isApproxDP {k n d : ℕ} [NeZero n] [Nonempty (Fin n)]
    (hk : k ≤ n) (f : X → E d) (hf : Measurable f) {δ : ℝ}
    (hδ : (k : ℝ) / n ≤ δ) :
    IsApproxDP (vectorCyclicSubsampleRelease hk f hf) 0 δ := by
  apply vectorIndexedSubsampleRelease_isApproxDP
  intro i
  rw [vectorUniformStart_measure_selected hk i]
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  rw [← ENNReal.ofReal_natCast k, ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_div_of_pos hn]
  exact ENNReal.ofReal_le_ofReal hδ

/-- Report the mean of a uniformly sampled size-`k` subset of the record
indices, with zero reported for the empty subset. -/
def vectorUniformSubsampleRelease {k n d : ℕ}
    (hk : k ≤ n) (f : X → E d) (hf : Measurable f) : Mechanism X (E d) n :=
  vectorIndexedSubsampleRelease (vectorUniformSubsetIndices k n) (vectorUniformSubsetLaw hk) f hf

/-- Each record is included in the uniform subset with probability exactly
`k / n`, giving the corresponding additive privacy guarantee. -/
theorem vectorUniformSubsampleRelease_isApproxDP {k n d : ℕ}
    (hk : k ≤ n) (f : X → E d) (hf : Measurable f) {δ : ℝ}
    (hδ : (k : ℝ) / n ≤ δ) :
    IsApproxDP (vectorUniformSubsampleRelease hk f hf) 0 δ := by
  apply vectorIndexedSubsampleRelease_isApproxDP
  intro i
  rw [vectorUniformSubsetLaw_measure_selected hk i]
  have hn : (0 : ℝ) < n := by exact_mod_cast Fin.pos i
  rw [← ENNReal.ofReal_natCast k, ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_div_of_pos hn]
  exact ENNReal.ofReal_le_ofReal hδ

/-- The uniformly sampled subset retains an iid law at its cardinality. -/
theorem vectorUniformSubsampleRelease_risk_le {k n d : ℕ}
    (hk : k ≤ n) (f : X → E d) (hf : Measurable f) {B : ℝ}
    (hB : 0 ≤ B) (hfB : ∀ x, ‖f x‖ ≤ B) (P : Measure X) [IsProbabilityMeasure P] :
    mechanismRisk (vectorUniformSubsampleRelease hk f hf) (iidLaw P n)
      (fun z => ENNReal.ofReal (‖z - ∫ x, f x ∂P‖ ^ 2)) ≤
      ENNReal.ofReal (if k = 0 then B^2 else B^2 / k) :=
  vectorIndexedSubsampleRelease_risk_le (vectorUniformSubsetIndices k n) (vectorUniformSubsetLaw hk)
    f hf hB hfB P

/-- The uniform floor-sized subsample attaining the high-dimensional upper
bound in the subsampling regime. -/
theorem exists_vectorSubsampleRelease {n d : ℕ} (hn : 0 < n) (f : X → E d)
    (hf : Measurable f) {B δ : ℝ} (hB : 0 ≤ B) (hfB : ∀ x, ‖f x‖ ≤ B)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ M : Mechanism X (E d) n, IsApproxDP M 0 δ ∧
      ∀ (P : ProbabilityMeasure X),
        mechanismRisk M (iidLaw (P : Measure X) n)
          (fun z => ENNReal.ofReal (‖z - ∫ x, f x ∂(P : Measure X)‖ ^ 2)) ≤
        ENNReal.ofReal (2 * B ^ 2 * min 1 ((n : ℝ) * δ)⁻¹) := by
  let x := (n : ℝ) * δ
  let k := ⌊x⌋₊
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hx : 0 < x := mul_pos hnR hδ
  have hkx : (k : ℝ) ≤ x := Nat.floor_le hx.le
  have hk : k ≤ n := by
    have hxn : x ≤ (n : ℝ) := by
      dsimp [x]
      exact (mul_le_mul_of_nonneg_left hδ1 hnR.le).trans_eq (mul_one _)
    exact_mod_cast hkx.trans hxn
  refine ⟨vectorUniformSubsampleRelease hk f hf, vectorUniformSubsampleRelease_isApproxDP hk f hf
    ((div_le_iff₀ hnR).2 (by simpa only [x, mul_comm] using hkx)), ?_⟩
  intro P
  apply (vectorUniformSubsampleRelease_risk_le hk f hf hB hfB (P : Measure X)).trans
  apply ENNReal.ofReal_le_ofReal
  have hlt : x < (k : ℝ) + 1 := Nat.lt_floor_add_one x
  by_cases hk0 : k = 0
  · have hx1 : x < 1 := by simpa [hk0] using hlt
    simp only [hk0, if_pos]
    rw [min_eq_left (by change 1 ≤ x⁻¹; exact (one_le_inv₀ hx).2 hx1.le)]
    nlinarith [sq_nonneg B]
  · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
    have hkpos : 0 < (k : ℝ) := lt_of_lt_of_le zero_lt_one hk1
    have hx2 : x ≤ 2 * k := by linarith
    simp only [hk0, if_false]
    change B ^ 2 / k ≤ 2 * B ^ 2 * min 1 x⁻¹
    rw [mul_min_of_nonneg _ _ (by positivity)]
    apply le_min
    · rw [div_le_iff₀ hkpos, mul_one]
      nlinarith [mul_nonneg (sq_nonneg B) (sub_nonneg.mpr hk1)]
    · have hr : (k : ℝ)⁻¹ ≤ 2 * x⁻¹ := by
        rw [inv_eq_one_div, ← div_eq_mul_inv, div_le_div_iff₀ hkpos hx]
        simpa using hx2
      rw [div_eq_mul_inv, mul_comm (2 : ℝ), mul_assoc]
      exact mul_le_mul_of_nonneg_left hr (sq_nonneg B)

private theorem vectorMeanMinimaxRisk_subsample (n : ℕ) (hn : 0 < n)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (f : X → E d) (hf : Measurable f) (r : ℝ) (hr : 0 ≤ r) (hfr : ∀ x, ‖f x‖ ≤ r) :
    vectorMeanMinimaxRisk f n ε δ ≤ ENNReal.ofReal (2 * r ^ 2 * min 1 ((n : ℝ) * δ)⁻¹) := by
  obtain ⟨M, hM, hR⟩ := exists_vectorSubsampleRelease hn f hf hr hfr hδ hδ1
  exact vectorMeanMinimaxRisk_le_release f M (isApproxDP_mono M hM hε le_rfl) _ hR

/-- Subsampling provides the upper half of the high-dimensional rate on all
three full record domains. The upper bound itself needs only positive `δ`. -/
theorem vectorMinimaxRisk_subsampling_upper (d n : ℕ) (hn : 0 < n)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    vectorSignMinimaxRisk d n ε δ ≤ ENNReal.ofReal (2 * d * min 1 ((n : ℝ) * δ)⁻¹) ∧
      vectorCubeMinimaxRisk d n ε δ ≤ ENNReal.ofReal (2 * d * min 1 ((n : ℝ) * δ)⁻¹) ∧
      vectorBallMinimaxRisk d n ε δ ≤ ENNReal.ofReal (2 * min 1 ((n : ℝ) * δ)⁻¹) := by
  have hs : Measurable (vectorSignRecordValue (d := d)) := measurable_of_finite _
  have hd : 0 ≤ (d : ℝ) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have h := vectorMeanMinimaxRisk_subsample n hn hε hδ hδ1 vectorSignRecordValue hs
      (Real.sqrt d) (Real.sqrt_nonneg d) (fun x => (vectorSignRecordValue_norm x).le)
    rwa [Real.sq_sqrt hd] at h
  · have h := vectorMeanMinimaxRisk_subsample n hn hε hδ hδ1 (fun x : VectorCubeRecord d => x.val)
      measurable_subtype_coe (Real.sqrt d) (Real.sqrt_nonneg d) vectorCubeRecord_norm_le
    rwa [Real.sq_sqrt hd] at h
  · have h := vectorMeanMinimaxRisk_subsample n hn hε hδ hδ1 (fun x : VectorBallRecord d => x.val)
      measurable_subtype_coe 1 zero_le_one (fun x => x.property)
    simpa only [vectorBallMinimaxRisk, one_pow, mul_one] using h

end FormalDP
