import FormalDP.PrivateStatistics.RandomCopyPrivacy
import FormalDP.PrivateStatistics.ReplacementComparison
import FormalDP.Probability.Counts
import FormalDP.Probability.Kernels
import Mathlib.Probability.Distributions.Uniform

/-! The actual label-sampled population and its replacement multiplicities. -/

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP

variable {X : Type*} [MeasurableSpace X] {n m : ℕ}

/-- Observations are selected by the labels, with repetitions retained. -/
def replicatedSample (C : Dataset X m) (labels : Dataset (Fin m) n) : Dataset X n :=
  fun j => C (labels j)

/-- The empirical population of the latent rows. -/
def empiricalRowLaw [NeZero m] (C : Dataset X m) : Measure X :=
  (PMF.uniformOfFintype (Fin m)).toMeasure.map C

instance [NeZero m] (C : Dataset X m) : IsProbabilityMeasure (empiricalRowLaw C) := by
  unfold empiricalRowLaw
  exact Measure.isProbabilityMeasure_map (measurable_of_finite C).aemeasurable

/-- The observed data are conditionally iid from the actual empirical population. -/
theorem replicatedSample_law [NeZero m] (C : Dataset X m) :
    (iidLaw (PMF.uniformOfFintype (Fin m)).toMeasure n).map (replicatedSample C) =
      iidLaw (empiricalRowLaw C) n := by
  exact iidLaw_map _ _ C (measurable_of_finite C)

omit [MeasurableSpace X] in
/-- Replacing a latent row can edit only observations whose labels use it. -/
theorem replicatedSample_changeCount_le (C : Dataset X m) (labels : Dataset (Fin m) n)
    (i : Fin m) (row : X) :
    datasetChangeCount (replicatedSample C labels)
      (replicatedSample (Function.update C i row) labels) ≤ datasetCounts labels i := by
  classical
  unfold datasetChangeCount datasetCounts
  simp only [Fintype.card_subtype]
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  by_contra hi
  apply hj
  simp [replicatedSample, Function.update_of_ne hi]

/-- The mean of an empirical population is the mean of its latent rows. -/
theorem empiricalRowLaw_integral [NeZero m] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    (C : Dataset X m) (f : X → F) (hf : Measurable f) :
    (∫ x, f x ∂empiricalRowLaw C) = ((m : ℝ)⁻¹) • ∑ i, f (C i) := by
  let P := (PMF.uniformOfFintype (Fin m)).toMeasure
  unfold empiricalRowLaw
  rw [integral_map (measurable_of_finite C).aemeasurable hf.aestronglyMeasurable, integral_fintype
    Integrable.of_finite, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change P.real {i} • f (C i) = _
  have h : P.real {i} = (m : ℝ)⁻¹ := by
    rw [measureReal_def, show P = (PMF.uniformOfFintype (Fin m)).toMeasure from rfl,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.uniformOfFintype_apply,
      Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [h]

/-- Equal-label indicators from a uniform finite label are Bernoulli with
probability the reciprocal of the number of latent rows. -/
theorem uniformLabel_map_indicator [NeZero m] (i : Fin m) :
    (PMF.uniformOfFintype (Fin m)).toMeasure.map (fun a => decide (a = i)) =
      bernoulliMeasure true false
        ⟨(m : ℝ)⁻¹, inv_nonneg.mpr (by positivity),
          inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne m))⟩ := by
  let P := (PMF.uniformOfFintype (Fin m)).toMeasure
  let p : Icc (0 : ℝ) 1 := ⟨(m : ℝ)⁻¹, inv_nonneg.mpr (by positivity),
    inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne m))⟩
  let Q := P.map (fun a => decide (a = i))
  let R := bernoulliMeasure true false p
  haveI : IsProbabilityMeasure Q := Measure.isProbabilityMeasure_map (measurable_of_finite _).aemeasurable
  haveI : IsProbabilityMeasure R := by unfold R; infer_instance
  have h : Q {true} = R {true} := by
    rw [show Q = P.map (fun a => decide (a = i)) from rfl,
      Measure.map_apply (measurable_of_finite _) (measurableSet_singleton true),
      show (fun a => decide (a = i)) ⁻¹' {true} = {i} from by ext a; simp,
      show P = (PMF.uniformOfFintype (Fin m)).toMeasure from rfl,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.uniformOfFintype_apply, Fintype.card_fin,
      show R = bernoulliMeasure true false p from rfl,
      bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton _) (by simp) (by simp),
      ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal,
      ENNReal.ofReal_inv_of_pos (show (0 : ℝ) < m by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)),
      ENNReal.ofReal_natCast]
  change Q = R
  apply Measure.ext_of_singleton
  intro b
  cases b
  · have he : ({false} : Set Bool) = ({true} : Set Bool)ᶜ := by ext x; cases x <;> simp
    rw [he, measure_compl (measurableSet_singleton true) (measure_ne_top Q _),
      measure_compl (measurableSet_singleton true) (measure_ne_top R _), h, measure_univ, measure_univ]
  · exact h

/-- The number of observations at a fixed latent row has the exact
binomial law with probability `1/m`, including empty observed samples. -/
theorem replicatedSample_labelCount_mass [NeZero m] (i : Fin m) (k : Fin (n + 1)) :
    ((iidLaw (PMF.uniformOfFintype (Fin m)).toMeasure n).map
      (fun ℓ : Dataset (Fin m) n =>
        bernoulliPositiveCount (fun j => decide (ℓ j = i)))) {k} =
      ENNReal.ofReal (bernoulliCountMass n ((m : ℝ)⁻¹) k) := by
  let f (ℓ : Dataset (Fin m) n) (j : Fin n) := decide (ℓ j = i)
  change ((iidLaw (PMF.uniformOfFintype (Fin m)).toMeasure n).map
    (bernoulliPositiveCount ∘ f)) {k} = _
  rw [← Measure.map_map (measurable_of_finite bernoulliPositiveCount) (measurable_of_finite f)]
  have hf : (iidLaw (PMF.uniformOfFintype (Fin m)).toMeasure n).map f =
      bernoulliSampleLaw n
        ⟨(m : ℝ)⁻¹, inv_nonneg.mpr (by positivity),
          inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne m))⟩ := by
    rw [iidLaw_map _ _ (fun a => decide (a = i)) (measurable_of_finite _), uniformLabel_map_indicator]
    rfl
  rw [hf, bernoulliSampleLaw_map_positiveCount_singleton]

private theorem replicatedSample_labelCount_value (labels : Dataset (Fin m) n) (i : Fin m) :
    (bernoulliPositiveCount (fun j => decide (labels j = i))).val =
      datasetCounts labels i := by
  classical
  simp [bernoulliPositiveCount, datasetCounts, Fintype.card_subtype]

/-- Expectations of any function of the actual replication count are
computed under its exact finite binomial law. -/
theorem replicatedSample_labelCount_integral [NeZero m] (i : Fin m) (f : ℕ → ℝ) :
    (∫ labels : Dataset (Fin m) n, f (datasetCounts labels i)
      ∂iidLaw (PMF.uniformOfFintype (Fin m)).toMeasure n) =
      ∑ k : Fin (n + 1), bernoulliCountMass n ((m : ℝ)⁻¹) k * f k.val := by
  let c (labels : Dataset (Fin m) n) :=
    bernoulliPositiveCount (fun j => decide (labels j = i))
  let g (k : Fin (n + 1)) := f k.val
  have hc : Measurable c := measurable_of_finite _
  have hg : Measurable g := measurable_of_finite _
  simp_rw [← replicatedSample_labelCount_value (i := i)]
  change (∫ labels, g (c labels) ∂iidLaw (PMF.uniformOfFintype (Fin m)).toMeasure n) = _
  rw [← integral_map hc.aemeasurable hg.aestronglyMeasurable, integral_fintype Integrable.of_finite]
  apply Finset.sum_congr rfl
  intro k _
  rw [smul_eq_mul, measureReal_def, show c = _ from rfl, replicatedSample_labelCount_mass,
    ENNReal.toReal_ofReal (bernoulliCountMass_nonneg n (by positivity)
      (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne m))) k)]

/-- The moment of the actual group multiplier, also at twice the privacy
parameter for the multiplicative term in the replicated score argument. -/
theorem replicatedSample_labelCount_expMoment [NeZero m] (i : Fin m) (ε : ℝ) :
    (∫ labels : Dataset (Fin m) n, Real.exp ((datasetCounts labels i : ℝ) * ε)
      ∂iidLaw (PMF.uniformOfFintype (Fin m)).toMeasure n) =
      (1 + ((m : ℝ)⁻¹) * (Real.exp ε - 1)) ^ n := by
  rw [replicatedSample_labelCount_integral i (fun a => Real.exp ((a : ℝ) * ε))]
  exact bernoulliCountMass_expMoment n ((m : ℝ)⁻¹) ε

/-- The squared multiplicity under the actual sampled labels has a controlled
exponential moment. This is the moment used for changing a whole latent type. -/
theorem replicatedSample_labelCount_weightedSecondMoment_le [NeZero m] (i : Fin m)
    {ε : ℝ} (hε : 0 ≤ ε) :
    let meanCount := (n : ℝ) * (m : ℝ)⁻¹
    (∫ labs : Dataset (Fin m) n, (datasetCounts labs i : ℝ)^2 *
      Real.exp ((datasetCounts labs i : ℝ) * ε)
      ∂iidLaw (PMF.uniformOfFintype (Fin m)).toMeasure n) ≤
      (meanCount * Real.exp ε + (meanCount * Real.exp ε)^2) * Real.exp (meanCount * (Real.exp ε - 1)) := by
  dsimp only
  rw [replicatedSample_labelCount_integral i (fun k : ℕ => (k : ℝ)^2 * Real.exp ((k : ℝ) * ε))]
  have h := bernoulliCountMass_weightedSecondMoment_le n (p := (m : ℝ)⁻¹)
    (z := Real.exp ε) (by positivity)
    (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)))
    (Real.one_le_exp hε)
  refine le_trans ?_ h
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro k _
  rw [Real.exp_nat_mul]
  ring

/-- The exact directed group defect, averaged over the actual sampled label
count for an active multiplicative budget. -/
theorem replicatedSample_labelCount_groupDefect [NeZero m] (i : Fin m) (ε δ : ℝ) :
    (∫ labels : Dataset (Fin m) n,
      δ * (Real.exp ((datasetCounts labels i : ℝ) * ε) - 1) / (Real.exp ε - 1)
      ∂iidLaw (PMF.uniformOfFintype (Fin m)).toMeasure n) =
      δ * ((1 + ((m : ℝ)⁻¹) * (Real.exp ε - 1)) ^ n - 1) / (Real.exp ε - 1) := by
  rw [replicatedSample_labelCount_integral i
    (fun a => δ * (Real.exp ((a : ℝ) * ε) - 1) / (Real.exp ε - 1))]
  calc
    _ = (δ / (Real.exp ε - 1)) *
        ((∑ k : Fin (n + 1), bernoulliCountMass n ((m : ℝ)⁻¹) k * Real.exp ((k.val : ℝ) * ε))
          - ∑ k : Fin (n + 1), bernoulliCountMass n ((m : ℝ)⁻¹) k) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by
      rw [bernoulliCountMass_expMoment, bernoulliCountMass_sum]
      ring

section ReplicatedRelease

variable {Y : Type*} [MeasurableSpace Y]

private theorem measurable_replicatedSample_rows (labels : Dataset (Fin m) n) :
    Measurable (fun C : Dataset X m => replicatedSample C labels) :=
  measurable_pi_lambda _ (fun j => measurable_pi_apply (labels j))

/-- The actual release on the latent rows for a fixed vector of observed labels. -/
def replicatedMechanism (M : Mechanism X Y n) (labels : Dataset (Fin m) n) : Mechanism X Y m :=
  ⟨M.kernel.comap (fun C => replicatedSample C labels) (measurable_replicatedSample_rows labels),
    inferInstance⟩

/-- The repeated-record edit count gives both DP comparisons between the
original and fresh-row output at each fixed latent input and label vector. -/
theorem replicatedFreshRow_group_privacy (M : Mechanism X Y n)
    (P : Measure X) [IsProbabilityMeasure P] (labels : Dataset (Fin m) n)
    (C : Dataset X m) (i : Fin m) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hM : IsApproxDP M ε δ) (A : Set Y) (hA : MeasurableSet A) :
    let k := datasetCounts labels i
    let c := recordContractionFactor ε 1 ^ k
    let b := recordContractionDefect ε δ 1 k
    (replicatedMechanism M labels).kernel C A ≤
      c * iidFreshReplacementKernel (replicatedMechanism M labels) P i C A + b ∧
    iidFreshReplacementKernel (replicatedMechanism M labels) P i C A ≤
      c * (replicatedMechanism M labels).kernel C A + b := by
  let k := datasetCounts labels i
  let c := recordContractionFactor ε 1 ^ k
  let b := recordContractionDefect ε δ 1 k
  let N := replicatedMechanism M labels
  let F (y : X) := N.kernel (Function.update C i y) A
  have hF : Measurable F :=
    (N.kernel.measurable_coe hA).comp
      (measurable_update'.comp (measurable_const.prodMk measurable_id))
  have hpt (y : X) : N.kernel C A ≤ c * F y + b :=
    hM.changeCount_bound_of_le M hε hδ _ _ (replicatedSample_changeCount_le C labels i y) A hA
  have hback (y : X) : F y ≤ c * N.kernel C A + b :=
    hM.changeCount_bound_of_le M hε hδ _ _
      (by rw [datasetChangeCount_symm]; exact replicatedSample_changeCount_le C labels i y) A hA
  change N.kernel C A ≤ c * iidFreshReplacementKernel N P i C A + b ∧
    iidFreshReplacementKernel N P i C A ≤ c * N.kernel C A + b
  rw [iidFreshReplacementKernel_event N P i C A hA]
  change N.kernel C A ≤ c * (∫⁻ y, F y ∂P) + b ∧
    (∫⁻ y, F y ∂P) ≤ c * N.kernel C A + b
  constructor
  · have h := lintegral_mono (μ := P) hpt
    rw [lintegral_add_left (measurable_const.mul hF), lintegral_const_mul _ hF] at h
    simpa [lintegral_const, measure_univ] using h
  · simpa [lintegral_const, measure_univ] using lintegral_mono (μ := P) hback

/-- The observed labels are independently uniform conditional on every set of latent rows. -/
def replicatedLabelLaw (m n : ℕ) [NeZero m] : Measure (Dataset (Fin m) n) :=
  iidLaw (PMF.uniformOfFintype (Fin m)).toMeasure n

instance (m n : ℕ) [NeZero m] : IsProbabilityMeasure (replicatedLabelLaw m n) := by
  unfold replicatedLabelLaw
  infer_instance

private theorem measurable_joint_replicatedSample :
    Measurable (fun z : Dataset X m × Dataset (Fin m) n => replicatedSample z.1 z.2) := by
  apply measurable_from_prod_countable_left
  intro labels
  exact measurable_pi_lambda _ (fun j => measurable_pi_apply (labels j))

/-- Original release on the replicated sample, with the sampled labels averaged out. -/
def replicatedAveragedMechanism [NeZero m] (M : Mechanism X Y n) : Mechanism X Y m :=
  ⟨averagedKernel (M.kernel.comap _ measurable_joint_replicatedSample) (replicatedLabelLaw m n),
    inferInstance⟩

/-- Its output law is exactly the estimator's iid output at the empirical population. -/
theorem replicatedAveragedMechanism_apply [NeZero m] (M : Mechanism X Y n)
    (C : Dataset X m) :
    (replicatedAveragedMechanism M).kernel C =
      M.kernel ∘ₘ iidLaw (empiricalRowLaw C) n := by
  change averagedKernel (M.kernel.comap _ measurable_joint_replicatedSample)
    (replicatedLabelLaw m n) C = _
  rw [averagedKernel_apply, ← replicatedSample_law C]
  ext A hA
  rw [Measure.bind_apply hA (Kernel.aemeasurable _), Measure.bind_apply hA M.kernel.aemeasurable,
    lintegral_map (M.kernel.measurable_coe hA) (measurable_of_finite _)]
  rfl

end ReplicatedRelease

end FormalDP
end
