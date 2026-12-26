import FormalDP.Probability.IID
import FormalDP.Privacy.RenyiComposition
import FormalDP.Probability.Counts
import FormalDP.Probability.UniformPMF
import FormalDP.Statistics.Experiments.Counts

/-!
# PrivateStatistics / ExperimentReduction

Frozen cell laws and symmetrization reduce private experiments to mechanisms on count vectors.
-/

section

/-! Frozen finite-cell randomization preceding `lem:trans-partition-score-approx`.
Each record is independently drawn from its fixed cell law. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace FormalDP
variable {C X Y : Type*} [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C]
  [MeasurableSpace X] [MeasurableSpace Y] {n : ℕ}

/-- The actual frozen mechanism, obtained by sampling within cells and running M. -/
def Mechanism.frozenCell (M : Mechanism X Y n) (R : C → Measure X)
    [∀ c, IsProbabilityMeasure (R c)] : Mechanism C Y n where
  kernel := M.kernel ∘ₖ cellDatasetKernel R
  markov := inferInstance

/-- Exact frozen-channel formula with independent conditional draws. -/
theorem Mechanism.frozenCell_apply (M : Mechanism X Y n) (R : C → Measure X)
    [∀ c, IsProbabilityMeasure (R c)] (c : Dataset C n) :
    (M.frozenCell R).kernel c = M.kernel ∘ₘ Measure.pi (fun i => R (c i)) := rfl

omit [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C] [MeasurableSpace X] in
/-- Common tables couple frozen inputs with at most one changed original record. -/
theorem frozenCell_table_atMostOne {c e : Dataset C n} (h : Adjacent c e)
    (t : Dataset (C → X) n) : AtMostOneChange (fun i => t i (c i)) (fun i => t i (e i)) := by
  obtain ⟨k, hk, hrest⟩ := h
  intro i j hi hj
  have hi' : i = k := by
    by_contra hne
    exact hi (congrArg (t i) (hrest i hne))
  have hj' : j = k := by
    by_contra hne
    exact hj (congrArg (t j) (hrest j hne))
  exact hi'.trans hj'.symm

/-- Frozen conditional sampling preserves the full zCDP budget by common-table mixing.
The likelihood-statistic mixture reduction allows arbitrary measurable output spaces. -/
theorem Mechanism.frozenCell_isZCDP
    (M : Mechanism X Y n) (R : C → Measure X) [∀ c, IsProbabilityMeasure (R c)]
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hM : IsZCDP M ρ) : IsZCDP (M.frozenCell R) ρ := by
  intro c e hce a
  have hm (c : Dataset C n) :
      (M.frozenCell R).kernel c =
        M.kernel.comap (fun t : Dataset (C → X) n => fun i => t i (c i)) (by fun_prop) ∘ₘ
          iidLaw (Measure.pi R) n := by
    rw [M.frozenCell_apply, ← cellDataset_table_map R c]
    ext B hB
    rw [Measure.bind_apply hB M.kernel.aemeasurable,
      Measure.bind_apply hB (Kernel.aemeasurable _),
      lintegral_map (M.kernel.measurable_coe hB) (by fun_prop)]
    rfl
  rw [hm c, hm e]
  apply renyiDivergence_mixture_le
  intro t
  exact (isZCDP_iff_atMostOneChange M ρ hρ).mp hM _ _ (frozenCell_table_atMostOne hce t) a

/-- Frozen output equals the original mechanism output at any center whose cell mixture is P. -/
theorem Mechanism.frozenCell_iidLaw (M : Mechanism X Y n) (R : C → Measure X)
    [∀ c, IsProbabilityMeasure (R c)] (q : Measure C) [IsProbabilityMeasure q]
    (P : Measure X) (hP : cellKernel R ∘ₘ q = P) :
    (M.frozenCell R).kernel ∘ₘ iidLaw q n = M.kernel ∘ₘ iidLaw P n := by
  change (M.kernel ∘ₖ cellDatasetKernel R) ∘ₘ iidLaw q n = _
  rw [← Measure.comp_assoc, cellDatasetKernel_iidLaw, hP]

/-- The frozen partition experiment exists as an actual mechanism, preserves privacy,
and has exactly the original output marginal at its frozen center. -/
theorem Mechanism.exists_frozenPartition
    (M : Mechanism X Y n) (P : Measure X) [IsProbabilityMeasure P]
    (f : X → C) (hf : Measurable f) (hpos : ∀ c, P (f ⁻¹' {c}) ≠ 0)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hM : IsZCDP M ρ) :
    ∃ N : Mechanism C Y n, IsZCDP N ρ ∧
      N.kernel ∘ₘ iidLaw (P.map f) n = M.kernel ∘ₘ iidLaw P n ∧
      ∀ c, N.kernel c = M.kernel ∘ₘ Measure.pi (fun i => P[|f ⁻¹' {c i}]) := by
  letI (c : C) : IsProbabilityMeasure P[|f ⁻¹' {c}] := cond_isProbabilityMeasure (hpos c)
  letI : IsProbabilityMeasure (P.map f) := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  refine ⟨M.frozenCell (fun c => P[|f ⁻¹' {c}]), M.frozenCell_isZCDP _ hρ hM, ?_, ?_⟩
  · exact M.frozenCell_iidLaw _ _ P (cellKernel_conditional_mix P f hf)
  · intro c
    exact M.frozenCell_apply _ c

end FormalDP
end

end

section

/-! Finite-alphabet symmetrization in `lem:trans-symmetrization`.
The same uniform random permutation is used for every input dataset. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace FormalDP
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [Fintype X] [MeasurableSingletonClass X] {n : ℕ}

local instance : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
local instance : MeasurableSingletonClass (Equiv.Perm (Fin n)) := ⟨fun _ => trivial⟩

/-- The input mechanism after a supplied record permutation. -/
def permutationKernel (M : Mechanism X Y n) :
    Kernel (Dataset X n × Equiv.Perm (Fin n)) Y :=
  M.kernel.comap (fun u => u.1 ∘ u.2) (measurable_of_countable _)

instance permutationKernel_isMarkov (M : Mechanism X Y n) :
    IsMarkovKernel (permutationKernel M) := by
  unfold permutationKernel
  infer_instance

/-- Average the actual mechanism over all n! permutations, including n=0. -/
def Mechanism.symmetrize (M : Mechanism X Y n) : Mechanism X Y n where
  kernel := averagedKernel (permutationKernel M) (uniformOfFintype _).toMeasure
  markov := inferInstance

/-- The construction is exactly the equally weighted finite mixture in the manuscript. -/
theorem Mechanism.symmetrize_event (M : Mechanism X Y n) (S : Dataset X n)
    {B : Set Y} (hB : MeasurableSet B) :
    M.symmetrize.kernel S B =
      ∑ σ : Equiv.Perm (Fin n), M.kernel (S ∘ σ) B *
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞)⁻¹ := by
  rw [Mechanism.symmetrize, averagedKernel_apply,
    Measure.bind_apply hB (Kernel.aemeasurable _), lintegral_fintype]
  simp [permutationKernel, Kernel.comap_apply, uniformOfFintype_apply]

/-- Common permutation mixing preserves zCDP without increasing its budget. -/
theorem Mechanism.symmetrize_isZCDP (M : Mechanism X Y n) {ρ : ℝ} (hM : IsZCDP M ρ) :
    IsZCDP M.symmetrize ρ := by
  intro S T hST a
  change renyiDivergence a (averagedKernel _ _ S) (averagedKernel _ _ T) ≤ _
  rw [averagedKernel_apply, averagedKernel_apply]
  apply renyiDivergence_mixture_le
  intro σ
  exact hM (S ∘ σ) (T ∘ σ) (hST.permute σ) a

/-- The averaged kernel is invariant under every permutation of its input records. -/
theorem Mechanism.symmetrize_permute (M : Mechanism X Y n) (S : Dataset X n)
    (τ : Equiv.Perm (Fin n)) : M.symmetrize.kernel (S ∘ τ) = M.symmetrize.kernel S := by
  ext B hB
  rw [M.symmetrize_event _ hB, M.symmetrize_event _ hB]
  exact Equiv.sum_comp (Equiv.mulLeft τ) (fun (σ : Equiv.Perm (Fin n)) => M.kernel (S ∘ σ) B *
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞)⁻¹)

/-- Invariance is precisely sufficient to make the actual averaged law constant on count fibers. -/
theorem Mechanism.symmetrize_eq_of_counts (M : Mechanism X Y n) (S T : Dataset X n)
    (h : datasetCounts S = datasetCounts T) : M.symmetrize.kernel S = M.symmetrize.kernel T := by
  obtain ⟨σ, rfl⟩ := (datasetCounts_eq_iff S T).mp h
  exact M.symmetrize_permute T σ

/-- Symmetrization preserves the actual output law under every iid input distribution. -/
theorem Mechanism.symmetrize_iidLaw (M : Mechanism X Y n) (P : Measure X)
    [IsProbabilityMeasure P] :
    M.symmetrize.kernel ∘ₘ iidLaw P n = M.kernel ∘ₘ iidLaw P n := by
  classical
  ext B hB
  rw [Measure.bind_apply hB (Kernel.aemeasurable _),
    Measure.bind_apply hB M.kernel.aemeasurable]
  simp_rw [M.symmetrize_event _ hB]
  rw [lintegral_finsetSum _ (fun σ _ => measurable_of_countable _)]
  have hi (σ : Equiv.Perm (Fin n)) :
      (∫⁻ S, M.kernel (S ∘ σ) B *
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞)⁻¹ ∂iidLaw P n) =
      (∫⁻ S, M.kernel S B ∂iidLaw P n) *
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞)⁻¹ := by
    rw [lintegral_mul_const _ (measurable_of_countable _)]
    rw [(iidLaw_permute P σ).lintegral_comp (M.kernel.measurable_coe hB)]
  simp_rw [hi]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞) ≠ 0 := by simp
  rw [mul_left_comm, ENNReal.mul_inv_cancel hc (by simp), mul_one]

end FormalDP
end

end

section

/-! Actual count channels for the finite-alphabet lower bound.
Manuscript: `lem:trans-symmetrization` and `eq:trans-count-residual-notation`. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace FormalDP
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [Fintype X] [MeasurableSingletonClass X] {n : ℕ}

/-- The parameter-independent Markov channel on attainable full count profiles. -/
def Mechanism.countChannel (M : Mechanism X Y n) : Kernel (DatasetCountProfile X n) Y :=
  M.symmetrize.kernel.comap countRepresentative (measurable_of_countable _)

instance Mechanism.countChannel_isMarkov (M : Mechanism X Y n) :
    IsMarkovKernel M.countChannel := by
  unfold Mechanism.countChannel
  infer_instance

/-- The selected representative makes no difference: the factorization is pointwise in the dataset. -/
theorem Mechanism.countChannel_factor (M : Mechanism X Y n) (S : Dataset X n) :
    M.countChannel (datasetCountProfile S) = M.symmetrize.kernel S := by
  apply M.symmetrize_eq_of_counts
  exact countRepresentative_counts (datasetCountProfile S)

/-- The count experiment reproduces the original mechanism's output under every iid law. -/
theorem Mechanism.countChannel_iidLaw (M : Mechanism X Y n) (P : Measure X)
    [IsProbabilityMeasure P] :
    M.countChannel ∘ₘ iidCountLaw P n = M.kernel ∘ₘ iidLaw P n := by
  rw [← M.symmetrize_iidLaw P]
  ext B hB
  rw [Measure.bind_apply hB (Kernel.aemeasurable _),
    Measure.bind_apply hB (Kernel.aemeasurable _), iidCountLaw,
    lintegral_map (M.countChannel.measurable_coe hB) (measurable_of_countable _)]
  apply lintegral_congr
  intro S
  rw [M.countChannel_factor]

/-- Pushing the actual symmetrized input/output experiment to counts preserves its joint law. -/
theorem Mechanism.countChannel_joint_measurePreserving (M : Mechanism X Y n)
    (P : Measure X) [IsProbabilityMeasure P] :
    MeasurePreserving (fun z : Dataset X n × Y => (datasetCountProfile z.1, z.2))
      (iidLaw P n ⊗ₘ M.symmetrize.kernel) (iidCountLaw P n ⊗ₘ M.countChannel) := by
  have hm : Measurable (fun z : Dataset X n × Y => (datasetCountProfile z.1, z.2)) :=
    ((measurable_of_countable datasetCountProfile).comp measurable_fst).prodMk measurable_snd
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, Measure.compProd_apply (hs.preimage hm),
    Measure.compProd_apply hs, iidCountLaw,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) (measurable_of_countable _)]
  apply lintegral_congr
  intro S
  rw [M.countChannel_factor]
  rfl

/-- Privacy transfers to every pair of count profiles realized by neighboring datasets. -/
theorem Mechanism.countChannel_renyi_le (M : Mechanism X Y n) {ρ : ℝ} (hM : IsZCDP M ρ)
    (c c' : DatasetCountProfile X n) (h : CountAdjacent c c') (a : RenyiOrder) :
    renyiDivergence a (M.countChannel c) (M.countChannel c') ≤ ((a : ℝ) * ρ : ℝ) := by
  obtain ⟨S, T, hST, rfl, rfl⟩ := h
  rw [M.countChannel_factor, M.countChannel_factor]
  exact M.symmetrize_isZCDP hM S T hST a

/-- Full finite-alphabet symmetrization: one private mechanism, the same iid output laws,
and one parameter-independent count channel with exact pointwise factorization. -/
theorem Mechanism.exists_private_countChannel (M : Mechanism X Y n) {ρ : ℝ}
    (hM : IsZCDP M ρ) :
    ∃ (N : Mechanism X Y n) (Q : Kernel (DatasetCountProfile X n) Y),
      IsZCDP N ρ ∧ IsMarkovKernel Q ∧
      (∀ S, Q (datasetCountProfile S) = N.kernel S) ∧
      (∀ (P : Measure X) [IsProbabilityMeasure P],
        N.kernel ∘ₘ iidLaw P n = M.kernel ∘ₘ iidLaw P n) ∧
      (∀ (P : Measure X) [IsProbabilityMeasure P],
        Q ∘ₘ iidCountLaw P n = M.kernel ∘ₘ iidLaw P n) ∧
      (∀ c c', CountAdjacent c c' → ∀ a : RenyiOrder,
        renyiDivergence a (Q c) (Q c') ≤ ((a : ℝ) * ρ : ℝ)) := by
  exact ⟨M.symmetrize, M.countChannel, M.symmetrize_isZCDP hM, inferInstance,
    M.countChannel_factor, M.symmetrize_iidLaw, M.countChannel_iidLaw,
    M.countChannel_renyi_le hM⟩

/-- The actual output laws at neighboring attainable counts are mutually absolutely continuous. -/
theorem Mechanism.countChannel_mutuallyAC (M : Mechanism X Y n) {ρ : ℝ}
    (hM : IsZCDP M ρ) (c c' : DatasetCountProfile X n) (h : CountAdjacent c c') :
    M.countChannel c ≪ M.countChannel c' ∧ M.countChannel c' ≪ M.countChannel c := by
  obtain ⟨S, T, hST, rfl, rfl⟩ := h
  rw [M.countChannel_factor, M.countChannel_factor]
  exact ⟨(M.symmetrize_isZCDP hM).absolutelyContinuous _ S T hST,
    (M.symmetrize_isZCDP hM).absolutelyContinuous _ T S hST.symm⟩

/-- The shift likelihood ratio realizes exactly the neighboring output law.
This discharges the likelihood-ratio existence premise in the count-shift argument. -/
theorem Mechanism.countShift_withDensity_rnDeriv [DecidableEq X]
    (M : Mechanism X Y n) {ρ : ℝ} (hM : IsZCDP M ρ)
    (c : DatasetCountProfile X n) (a b : X) (hab : a ≠ b) (ha : 0 < c.val a) :
    (M.countChannel c).withDensity
      ((M.countChannel (countShift c a b hab ha)).rnDeriv (M.countChannel c)) =
      M.countChannel (countShift c a b hab ha) := by
  exact Measure.withDensity_rnDeriv_eq _ _
    (M.countChannel_mutuallyAC hM c _ (countShift_adjacent c a b hab ha)).2

/-- Joint count/output change of variables with the actual count mass ratio and actual
Radon–Nikodym likelihood ratio. This is the transport step of the count-shift residual proof. -/
theorem Mechanism.categoricalCountShift_integral {d : ℕ}
    (M : Mechanism (Option (Fin d)) Y n) {ρ : ℝ} (hM : IsZCDP M ρ)
    (q : CategoricalParameter d) (a b : Option (Fin d)) (hab : a ≠ b)
    (f : DatasetCountProfile (Option (Fin d)) n → Y → ℝ) :
    (∑ c : {c : DatasetCountProfile (Option (Fin d)) n // 0 < c.val a},
      (iidCountLaw (categoricalLaw q) n {c.val}).toReal *
        ((categoricalWeight q.val b * (c.val.val a : ℝ)) /
          (categoricalWeight q.val a * ((c.val.val b : ℝ) + 1))) *
        ∫ y, ((M.countChannel (countShift c.val a b hab c.property)).rnDeriv
          (M.countChannel c.val) y).toReal * f (countShift c.val a b hab c.property) y
          ∂(M.countChannel c.val)) =
      ∑ c : {c : DatasetCountProfile (Option (Fin d)) n // 0 < c.val b},
        (iidCountLaw (categoricalLaw q) n {c.val}).toReal * ∫ y, f c.val y ∂(M.countChannel c.val) := by
  have he : ∀ c : {c : DatasetCountProfile (Option (Fin d)) n // 0 < c.val a},
      (∫ y, ((M.countChannel (countShift c.val a b hab c.property)).rnDeriv
          (M.countChannel c.val) y).toReal * f (countShift c.val a b hab c.property) y
          ∂(M.countChannel c.val)) =
        ∫ y, f (countShift c.val a b hab c.property) y
          ∂(M.countChannel (countShift c.val a b hab c.property)) := by
    intro c
    exact MeasureTheory.integral_toReal_rnDeriv_mul
      (M.countChannel_mutuallyAC hM c.val _ (countShift_adjacent c.val a b hab c.property)).2
  simp_rw [he]
  exact categoricalCount_shift_sum q a b hab (fun c => ∫ y, f c y ∂(M.countChannel c))

end FormalDP
end

end
