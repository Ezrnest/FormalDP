import FormalDP.Privacy.ApproximateDP
import FormalDP.Probability.Counts

/-!
# Privacy / approximate DP symmetrization

This file formalizes `lem:categorical-symmetrization` from the transition
regime of the precise-efficiency manuscript: permutation symmetrization on a
finite alphabet, stated for arbitrary (not necessarily finite) alphabets as
long as all the measure-theoretic operations are available.

For a randomized mechanism `M` on ordered datasets, the permuted mechanism
`permuteMechanism σ M` reads the dataset through `σ`, and the symmetrized
mechanism `symmetrize M` is the equal-weight mixture of all `n!` permuted
mechanisms.  The three mathematical assertions of the manuscript are

* `isApproxDP_symmetrize`: symmetrization preserves `(ε, δ)`-DP;
* `symmetrize_bind_iidLaw`: symmetrization preserves the output law under every
  iid input law;
* `symmetrize_kernel_eq_of_counts_eq`: the symmetrized law depends on the data
  only through their category counts,
  with the count channel `countKernel` as its factorization
  (`isApproxDPKernel_countKernel`).
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace FormalDP

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z] {n : ℕ}

/-! ## Permutation of the input records -/

/-- Reading a dataset through the permutation `σ` is measurable.  This is the
measurability of the coordinatewise relabelling on the Pi type `Dataset X n`. -/
theorem measurable_permute_dataset (σ : Equiv.Perm (Fin n)) :
    Measurable (fun S : Dataset X n => S ∘ σ) :=
  measurable_pi_iff.mpr (fun i => measurable_pi_apply (σ i))

/-- The mechanism obtained from `M` by reading the dataset through `σ`, i.e.
with output law `M.kernel (S ∘ σ)`. -/
def permuteMechanism (σ : Equiv.Perm (Fin n)) (M : Mechanism X Z n) : Mechanism X Z n where
  kernel := M.kernel.comap (fun S : Dataset X n => S ∘ σ) (measurable_permute_dataset σ)
  markov := inferInstance

/-- The permuted mechanism acts by precomposition with the permutation. -/
theorem permuteMechanism_kernel (σ : Equiv.Perm (Fin n)) (M : Mechanism X Z n) :
    (permuteMechanism σ M).kernel =
      M.kernel.comap (fun S : Dataset X n => S ∘ σ) (measurable_permute_dataset σ) := rfl

/-- Eventwise description of the permuted mechanism. -/
theorem permuteMechanism_apply_event (σ : Equiv.Perm (Fin n)) (M : Mechanism X Z n)
    (S : Dataset X n) (A : Set Z) :
    (permuteMechanism σ M).kernel S A = M.kernel (S ∘ σ) A := by
  rw [permuteMechanism_kernel, Kernel.comap_apply]

/-! ## The uniform weight on the permutation group -/

/-- The uniform weight `1 / n!` on the finite permutation group. -/
def permWeight (n : ℕ) : ℝ≥0∞ := (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞)⁻¹

/-- The weights of the permutation group sum to one, including the empty sample. -/
theorem permWeight_sum (n : ℕ) :
    ∑ _σ : Equiv.Perm (Fin n), permWeight n = 1 := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  unfold permWeight
  exact ENNReal.mul_inv_cancel (by simp) (by simp)

/-- The mixing identity used to average the eventwise DP inequality: the
additive defect is absorbed because the permutation weights sum to one. -/
theorem permWeight_mix {a : Equiv.Perm (Fin n) → ℝ≥0∞} (c d : ℝ≥0∞) :
    ∑ σ : Equiv.Perm (Fin n), permWeight n * (c * a σ + d) =
      c * (∑ σ : Equiv.Perm (Fin n), permWeight n * a σ) + d := by
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    ring
  · rw [← Finset.sum_mul, permWeight_sum, one_mul]

/-! ## Symmetrization -/

/-- The equal-weight average of the `n!` permuted output laws. -/
def symmetrizeOutput (M : Mechanism X Z n) (S : Dataset X n) : Measure Z :=
  ∑ σ : Equiv.Perm (Fin n), permWeight n • M.kernel (S ∘ σ)

/-- The symmetrized output law is a measurable function of the dataset. -/
theorem measurable_symmetrizeOutput (M : Mechanism X Z n) :
    Measurable (fun S : Dataset X n => symmetrizeOutput M S) := by
  refine Measure.measurable_of_measurable_coe _ (fun A hA => ?_)
  simp only [symmetrizeOutput, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
  exact Finset.measurable_sum _ (fun σ _ => measurable_const.mul
    ((M.kernel.measurable_coe hA).comp (measurable_permute_dataset σ)))

/-- Each symmetrized output law is a probability measure. -/
theorem symmetrizeOutput_univ (M : Mechanism X Z n) (S : Dataset X n) :
    symmetrizeOutput M S Set.univ = 1 := by
  rw [symmetrizeOutput, Measure.finsetSum_apply]
  simp only [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact permWeight_sum n

/-- Permutation symmetrization of a mechanism: the mixture of the `n!` permuted
mechanisms with weight `1 / n!` each. -/
def symmetrize (M : Mechanism X Z n) : Mechanism X Z n where
  kernel := ⟨fun S => symmetrizeOutput M S, measurable_symmetrizeOutput M⟩
  markov := ⟨fun S => ⟨symmetrizeOutput_univ M S⟩⟩

/-- The symmetrized kernel is the finite mixture written in the manuscript. -/
theorem symmetrize_kernel (M : Mechanism X Z n) (S : Dataset X n) :
    (symmetrize M).kernel S = symmetrizeOutput M S := rfl

/-- Eventwise expansion of the symmetrized output law. -/
theorem symmetrize_apply_event (M : Mechanism X Z n) (S : Dataset X n) (A : Set Z) :
    (symmetrize M).kernel S A =
      ∑ σ : Equiv.Perm (Fin n), permWeight n * M.kernel (S ∘ σ) A := by
  change symmetrizeOutput M S A = _
  rw [symmetrizeOutput, Measure.finsetSum_apply]
  simp only [Measure.smul_apply, smul_eq_mul]

set_option linter.unusedVariables false in
/-- Symmetrization preserves `(ε, δ)`-differential privacy: averaging the
eventwise inequalities over the permutation group leaves the same budget.

The nonnegativity hypotheses `hε`, `hδ` are not needed by the averaging
argument itself (adjacency is irreflexive, so no reflexive case arises); they
are kept because they belong to the standing assumptions of the manuscript's
`lem:categorical-symmetrization`. -/
theorem isApproxDP_symmetrize (M : Mechanism X Z n) {ε δ : ℝ}
    (hM : IsApproxDP M ε δ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    IsApproxDP (symmetrize M) ε δ := by
  intro S T hST A hA
  rw [symmetrize_apply_event M S A, symmetrize_apply_event M T A]
  calc
    ∑ σ : Equiv.Perm (Fin n), permWeight n * M.kernel (S ∘ σ) A
        ≤ ∑ σ : Equiv.Perm (Fin n),
            permWeight n * (approxDPFactor ε * M.kernel (T ∘ σ) A + approxDPDefect δ) :=
          Finset.sum_le_sum (fun σ _ =>
            mul_le_mul_right (hM (S ∘ σ) (T ∘ σ) (hST.permute σ) A hA) _)
    _ = approxDPFactor ε *
          (∑ σ : Equiv.Perm (Fin n), permWeight n * M.kernel (T ∘ σ) A) + approxDPDefect δ :=
          permWeight_mix _ _

/-! ## Invariance and the count channel -/

/-- The symmetrized output law is invariant under every permutation of the
input records, by reindexing the finite mixture. -/
theorem symmetrize_permute (M : Mechanism X Z n) (S : Dataset X n)
    (τ : Equiv.Perm (Fin n)) :
    (symmetrize M).kernel (S ∘ τ) = (symmetrize M).kernel S := by
  ext A hA
  rw [symmetrize_apply_event M (S ∘ τ) A, symmetrize_apply_event M S A]
  exact Equiv.sum_comp (Equiv.mulLeft τ)
    (fun σ : Equiv.Perm (Fin n) => permWeight n * M.kernel (S ∘ σ) A)

/-- The symmetrized law depends on the data only through their category counts. -/
theorem symmetrize_kernel_eq_of_counts_eq (M : Mechanism X Z n) {S T : Dataset X n}
    (h : datasetCounts S = datasetCounts T) :
    (symmetrize M).kernel S = (symmetrize M).kernel T := by
  obtain ⟨σ, rfl⟩ := (datasetCounts_eq_iff S T).mp h
  exact symmetrize_permute M T σ

section FiniteAlphabet

variable [Fintype X] [MeasurableSingletonClass X]

/-- The count channel: the symmetrized output law read on attainable count
profiles, using a fixed representative of each profile. -/
def countKernel (M : Mechanism X Z n) : Kernel (DatasetCountProfile X n) Z :=
  (symmetrize M).kernel.comap countRepresentative (measurable_of_countable _)

/-- The count channel is Markov. -/
instance countKernel_isMarkov (M : Mechanism X Z n) : IsMarkovKernel (countKernel M) := by
  unfold countKernel
  infer_instance

omit [MeasurableSingletonClass X] in
/-- The count channel evaluates to the symmetrized law of any ordered realization. -/
theorem countKernel_apply (M : Mechanism X Z n) (c : DatasetCountProfile X n) :
    countKernel M c = (symmetrize M).kernel (countRepresentative c) := by
  rw [countKernel, Kernel.comap_apply]

omit [MeasurableSingletonClass X] in
/-- Pointwise factorization of the symmetrized mechanism through its counts: the
choice of representative is irrelevant. -/
theorem countKernel_factor (M : Mechanism X Z n) (S : Dataset X n) :
    countKernel M (datasetCountProfile S) = (symmetrize M).kernel S := by
  rw [countKernel_apply]
  exact symmetrize_kernel_eq_of_counts_eq M (countRepresentative_counts (datasetCountProfile S))

omit [MeasurableSingletonClass X] in
/-- Approximate DP descends to the count channel with respect to count
adjacency: this is `isApproxDP_symmetrize` combined with the factorization
`countKernel_factor`. -/
theorem isApproxDPKernel_countKernel (M : Mechanism X Z n) {ε δ : ℝ}
    (hM : IsApproxDP M ε δ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    IsApproxDPKernel (countKernel M) CountAdjacent ε δ := by
  intro c c' hcc A hA
  obtain ⟨S, T, hST, rfl, rfl⟩ := hcc
  rw [countKernel_factor M S, countKernel_factor M T]
  exact isApproxDP_symmetrize M hM hε hδ S T hST A hA

end FiniteAlphabet

/-! ## Preservation of the iid output law -/

/-- Symmetrization preserves the output law under every iid input law: each
permuted law integrates to the same value because the iid law is invariant
under record permutations. -/
theorem symmetrize_bind_iidLaw (M : Mechanism X Z n) (P : Measure X)
    [IsProbabilityMeasure P] :
    (symmetrize M).kernel ∘ₘ iidLaw P n = M.kernel ∘ₘ iidLaw P n := by
  ext B hB
  rw [Measure.bind_apply hB (Kernel.aemeasurable _),
    Measure.bind_apply hB M.kernel.aemeasurable]
  simp_rw [symmetrize_apply_event M _ B]
  rw [lintegral_finsetSum Finset.univ
    (f := fun (σ : Equiv.Perm (Fin n)) (S : Dataset X n) =>
      permWeight n * M.kernel (S ∘ σ) B)
    (fun σ _ => measurable_const.mul
      ((M.kernel.measurable_coe hB).comp (measurable_permute_dataset σ)))]
  have hi (σ : Equiv.Perm (Fin n)) :
      (∫⁻ S, permWeight n * M.kernel (S ∘ σ) B ∂iidLaw P n) =
        permWeight n * (∫⁻ S, M.kernel S B ∂iidLaw P n) := by
    calc
      (∫⁻ S, permWeight n * M.kernel (S ∘ σ) B ∂iidLaw P n)
          = permWeight n * (∫⁻ S, M.kernel (S ∘ σ) B ∂iidLaw P n) :=
            lintegral_const_mul (permWeight n) (f := fun S => M.kernel (S ∘ σ) B)
              ((M.kernel.measurable_coe hB).comp (measurable_permute_dataset σ))
      _ = permWeight n * (∫⁻ S, M.kernel S B ∂iidLaw P n) := by
            rw [(iidLaw_permute P σ).lintegral_comp (M.kernel.measurable_coe hB)]
  simp_rw [hi]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
  unfold permWeight
  rw [ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]

end FormalDP
