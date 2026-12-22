import FormalDP.Probability.Datasets
import Mathlib.Probability.Independence.Basic
import FormalDP.Probability.BoundedStatistics
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.ConditionalProbability
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fin.Embedding
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Probability / IID

Product laws describe independent samples and yield sensitivity bounds for empirical means.
-/

section

/-! The finite iid experiment in the setup of `subsec:setup`.
The one-observation law can be indexed by any parameter without imposing extra
measurability in that parameter. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace FormalDP
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The sample law on ordered datasets, including the empty dataset. -/
def iidLaw (P : Measure X) (n : ℕ) : Measure (Dataset X n) :=
  Measure.pi (fun _ : Fin n => P)

instance iidLaw_isProbability (P : Measure X) [IsProbabilityMeasure P] (n : ℕ) :
    IsProbabilityMeasure (iidLaw P n) := by
  unfold iidLaw
  infer_instance

instance iidLaw_sigmaFinite {μ : Measure X} [SigmaFinite μ] (n : ℕ) : SigmaFinite (iidLaw μ n) := by
  unfold iidLaw
  infer_instance

theorem iidLaw_rectangle (P : Measure X) [IsProbabilityMeasure P] (n : ℕ)
    (A : Fin n → Set X) : iidLaw P n (Set.univ.pi A) = ∏ i, P (A i) :=
  Measure.pi_pi _ _

theorem iidLaw_coordinate (P : Measure X) [IsProbabilityMeasure P] {n : ℕ} (i : Fin n) :
    (iidLaw P n).map (fun S => S i) = P :=
  (measurePreserving_eval (fun _ : Fin n => P) i).map_eq

theorem iidLaw_independent (P : Measure X) [IsProbabilityMeasure P] (n : ℕ) :
    iIndepFun (fun i : Fin n => fun S : Dataset X n => S i) (iidLaw P n) := by
  exact iIndepFun_pi (X := fun _ : Fin n => id) (fun _ => aemeasurable_id)

/-- Applying the same measurable observation map preserves the iid product structure. -/
theorem iidLaw_map (P : Measure X) [IsProbabilityMeasure P] (n : ℕ)
    (f : X → Y) (hf : Measurable f) :
    (iidLaw P n).map (fun S i => f (S i)) = iidLaw (P.map f) n := by
  letI : IsProbabilityMeasure (P.map f) := Measure.isProbabilityMeasure_map hf.aemeasurable
  exact Measure.pi_map_pi (fun _ => hf.aemeasurable)

theorem iidLaw_zero (P : Measure X) :
    iidLaw P 0 = Measure.dirac (fun i => Fin.elim0 i) :=
  Measure.pi_of_empty _ _
/-- Any realization by independent observations with common law has this dataset law. -/
theorem iidLaw_of_independent {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) (P : Measure X) {n : ℕ} (V : Fin n → Ω → X)
    (hV : ∀ i, AEMeasurable (V i) Q) (hind : iIndepFun V Q)
    (hlaw : ∀ i, Q.map (V i) = P) :
    Q.map (fun ω i => V i ω) = iidLaw P n := by
  rw [hind.map_fun_eq_pi_map hV]
  simp_rw [hlaw]
  rfl
/-- The measurable dataset obtained by replacing one coordinate. -/
theorem measurable_fixedRecord {n : ℕ} (i : Fin n) :
    Measurable (fun z : X × Dataset X n => Function.update z.2 i z.1) := by
  apply measurable_pi_lambda
  intro j
  by_cases hj : j = i
  · subst j
    simpa using (measurable_fst : Measurable (Prod.fst : X × Dataset X n → X))
  · simp only [Function.update_of_ne hj]
    fun_prop

/-- Every record permutation preserves the iid law, including the empty sample. -/
theorem iidLaw_permute (P : Measure X) [IsProbabilityMeasure P] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun S : Dataset X n => S ∘ σ) (iidLaw P n) (iidLaw P n) := by
  convert! measurePreserving_piCongrLeft (fun _ : Fin n => P) σ.symm using 1
  funext S i
  simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]

end FormalDP
end

end

section

noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {d n : ℕ}
/-- Mean of a globally diameter-bounded statistic. The empty mean is zero. -/
def empiricalMean (Φ : UnitDiameterStatistic X (E d)) (n : ℕ) (S : Dataset X n) : E d :=
  (n : ℝ)⁻¹ • ∑ i, Φ.toFun (S i)

theorem empiricalMean_measurable (Φ : UnitDiameterStatistic X (E d)) (n : ℕ) :
    Measurable (empiricalMean Φ n) := by
  have hm := Φ.measurable_toFun
  unfold empiricalMean
  fun_prop

@[simp] theorem empiricalMean_zero (Φ : UnitDiameterStatistic X (E d)) (S : Dataset X 0) :
    empiricalMean Φ 0 S = 0 := by simp [empiricalMean]

/-- One replacement changes only the corresponding summand. -/
theorem empiricalMean_sub_of_agree_off (Φ : UnitDiameterStatistic X (E d))
    (S T : Dataset X n) (i : Fin n) (hrest : ∀ j, j ≠ i → S j = T j) :
    empiricalMean Φ n S - empiricalMean Φ n T =
      (n : ℝ)⁻¹ • (Φ.toFun (S i) - Φ.toFun (T i)) := by
  rw [empiricalMean, empiricalMean, ← smul_sub, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_eq_single i
  · intro j _ hj
    rw [hrest j hj, sub_self]
  · simp

end FormalDP
end

end

section

/-! Actual finite-cell mixtures and their independent dataset laws. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace FormalDP
variable {C X : Type*} [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C]
  [MeasurableSpace X] {n : ℕ}

/-- Independent sampling from the fixed conditional law selected by every cell label. -/
def cellDatasetKernel (R : C → Measure X) [∀ c, IsProbabilityMeasure (R c)] :
    Kernel (Dataset C n) (Dataset X n) where
  toFun := fun c => Measure.pi (fun i => R (c i))
  measurable' := measurable_of_finite _

instance cellDatasetKernel_isMarkov (R : C → Measure X) [∀ c, IsProbabilityMeasure (R c)] :
    IsMarkovKernel (cellDatasetKernel (n := n) R) := ⟨fun c => by change IsProbabilityMeasure (Measure.pi (fun i : Fin n => R (c i))); infer_instance⟩

/-- One-record sampling from a specified cell distribution. -/
def cellKernel (R : C → Measure X) : Kernel C X where
  toFun := R
  measurable' := measurable_of_finite _

instance cellKernel_isMarkov (R : C → Measure X) [∀ c, IsProbabilityMeasure (R c)] :
    IsMarkovKernel (cellKernel R) := ⟨fun c => by change IsProbabilityMeasure (R c); infer_instance⟩

/-- Mixing independent cell draws is exactly iid sampling from the mixed one-record law. -/
theorem cellDatasetKernel_iidLaw (R : C → Measure X) [∀ c, IsProbabilityMeasure (R c)]
    (q : Measure C) [IsProbabilityMeasure q] :
    cellDatasetKernel (n := n) R ∘ₘ iidLaw q n = iidLaw (cellKernel R ∘ₘ q) n := by
  classical
  apply Eq.symm
  apply Measure.pi_eq
  intro B hB
  rw [Measure.bind_apply (MeasurableSet.univ_pi hB) (Kernel.aemeasurable _), lintegral_fintype]
  change (∑ c : Dataset C n, (Measure.pi (fun i => R (c i))) (Set.univ.pi B) *
    (iidLaw q n) {c}) = _
  simp only [Measure.pi_pi, iidLaw, Measure.pi_singleton]
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : Fin n) (c : C) => R c (B i) * q {c})]
  apply Finset.prod_congr rfl
  intro i hi
  rw [Measure.bind_apply (hB i) (Kernel.aemeasurable _), lintegral_fintype]
  rfl


omit [MeasurableSpace C] [MeasurableSingletonClass C] in
/-- A common table of independent cell draws realizes every cell dataset simultaneously. -/
theorem cellDataset_table_map (R : C → Measure X) [∀ c, IsProbabilityMeasure (R c)]
    (c : Dataset C n) :
    (iidLaw (Measure.pi R) n).map (fun t i => t i (c i)) = Measure.pi (fun i => R (c i)) := by
  have h (i : Fin n) : (Measure.pi R).map (fun t => t (c i)) = R (c i) :=
    (measurePreserving_eval R (c i)).map_eq
  haveI (i : Fin n) : IsProbabilityMeasure ((Measure.pi R).map (fun t => t (c i))) := by
    rw [h i]; infer_instance
  rw [iidLaw, Measure.pi_map_pi (fun i => (measurable_pi_apply (c i)).aemeasurable)]
  simp_rw [h]


/-- The finite partition conditional laws reconstruct the original probability measure. -/
theorem cellKernel_conditional_mix (P : Measure X) [IsProbabilityMeasure P]
    (f : X → C) (hf : Measurable f) :
    cellKernel (fun c => P[|f ⁻¹' {c}]) ∘ₘ P.map f = P := by
  classical
  ext B hB
  rw [Measure.bind_apply hB (Kernel.aemeasurable _), lintegral_fintype]
  change (∑ c, P[B | f ⁻¹' {c}] * (P.map f) {c}) = P B
  have h := congrArg (fun μ : Measure X => μ B) (sum_meas_smul_cond_fiber hf P)
  simpa only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply hf (measurableSet_singleton _), mul_comm] using h


end FormalDP
end

end

section

/-! Independently refreshing one coordinate preserves the finite iid law. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace FormalDP
variable {X : Type*} [MeasurableSpace X]

/-- The replacement sample is independent and has the same marginal law. -/
theorem iidLaw_refresh (P : Measure X) [IsProbabilityMeasure P] {n : ℕ} (i : Fin n) :
    (P.prod (iidLaw P n)).map (fun z => Function.update z.2 i z.1) = iidLaw P n := by
  classical
  apply (Measure.pi_eq (μ := fun _ : Fin n => P) ?_).symm
  intro A hA
  rw [Measure.map_apply (measurable_fixedRecord i) (MeasurableSet.univ_pi hA)]
  have he : (fun z : X × Dataset X n => Function.update z.2 i z.1) ⁻¹' Set.univ.pi A =
      A i ×ˢ Set.univ.pi (Function.update A i Set.univ) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_prod]
    constructor
    · intro h
      refine ⟨by simpa using h i, ?_⟩
      intro j
      by_cases hj : j = i
      · subst j; simp
      · simpa only [Function.update_of_ne hj] using h j
    · rintro ⟨hi, h⟩ j
      by_cases hj : j = i
      · subst j; simpa using hi
      · simpa only [Function.update_of_ne hj] using h j
  rw [he, Measure.prod_prod, iidLaw_rectangle]
  have hf : (fun j => P (Function.update A i Set.univ j)) =
      Function.update (fun j => P (A j)) i 1 := by
    funext j
    by_cases hj : j = i
    · subst j; simp
    · simp only [Function.update_of_ne hj]
  rw [hf, Finset.prod_update_of_mem (Finset.mem_univ i), one_mul]
  simpa only [Finset.sdiff_singleton_eq_erase] using
    Finset.mul_prod_erase Finset.univ (fun j => P (A j)) (Finset.mem_univ i)

/-- Nonnegative integration version of the iid refresh identity. -/
theorem lintegral_iidLaw_refresh (P : Measure X) [IsProbabilityMeasure P] {n : ℕ}
    (i : Fin n) (f : Dataset X n → ENNReal) (hf : Measurable f) :
    (∫⁻ z, f (Function.update z.2 i z.1) ∂(P.prod (iidLaw P n))) =
      ∫⁻ S, f S ∂iidLaw P n := by
  calc
    _ = ∫⁻ S, f S ∂((P.prod (iidLaw P n)).map (fun z => Function.update z.2 i z.1)) :=
      (lintegral_map hf (measurable_fixedRecord i)).symm
    _ = _ := by rw [iidLaw_refresh P i]
end FormalDP
end

end

section

/-! Exact iid law of two disjoint consecutive record blocks, including empty blocks. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP
variable {X : Type*} [MeasurableSpace X]

/-- Splitting consecutive iid records gives the product of the two iid laws. -/
theorem iidLaw_split_measurePreserving (P : Measure X) [SigmaFinite P] (n m : ℕ) :
    MeasurePreserving (fun S : Dataset X (n + m) =>
      (S ∘ Fin.castAddEmb m, S ∘ Fin.natAddEmb n))
      (iidLaw P (n + m)) ((iidLaw P n).prod (iidLaw P m)) := by
  have h₁ := (measurePreserving_piCongrLeft (fun _ : Fin (n + m) => P)
    (finSumFinEquiv : Fin n ⊕ Fin m ≃ Fin (n + m))).symm
  have h₂ := measurePreserving_sumPiEquivProdPi (fun _ : Fin n ⊕ Fin m => P)
  exact h₂.comp h₁

/-- An expectation over the two actual record blocks is an iterated iid
expectation. This is the independence identity needed for adaptive risk. -/
theorem iidLaw_split_lintegral (P : Measure X) [SigmaFinite P] (n m : ℕ)
    (f : Dataset X n → Dataset X m → ℝ≥0∞)
    (hf : Measurable (Function.uncurry f)) :
    (∫⁻ S, f (S ∘ Fin.castAddEmb m) (S ∘ Fin.natAddEmb n) ∂iidLaw P (n + m)) =
      ∫⁻ S₁, (∫⁻ S₂, f S₁ S₂ ∂iidLaw P m) ∂iidLaw P n := by
  exact ((iidLaw_split_measurePreserving P n m).lintegral_comp hf).trans
    (lintegral_prod _ hf.aemeasurable)
end FormalDP
end

end

section

/-! Splitting an arbitrary (heterogeneous) independent product law at a single
coordinate.  The coordinate factors need not be equal, so this applies to the
cell-conditional reconstruction laws `Measure.pi (fun i => Q (c i))` of
`lem:private-sample-reconstruction`. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace FormalDP
variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace X]

/-- Expectation split of an arbitrary product law at one coordinate, with the
outer product law kept as `Measure.pi R`.  The inner integrand
`z ↦ g (Function.update y i₀ z)` only depends on `y` through the coordinates
other than `i₀`, so re-integrating the replaced coordinate factor against the
original factor `R i₀` reproduces the integral.  Setting `ρ = R i₀` in the
one-coordinate replacement identity recovers this statement. -/
theorem Measure.pi_update_lintegral (R : ι → Measure X) [∀ i, IsProbabilityMeasure (R i)]
    (i₀ : ι) (g : (ι → X) → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ x, g x ∂(Measure.pi R)) =
      ∫⁻ y, (∫⁻ z, g (Function.update y i₀ z) ∂(R i₀)) ∂(Measure.pi R) := by
  classical
  have hmeas : Measurable (fun z : (ι → X) × X => Function.update z.1 i₀ z.2) := by
    apply measurable_pi_lambda
    intro j
    by_cases hj : j = i₀
    · subst hj
      simpa using (measurable_snd : Measurable (Prod.snd : (ι → X) × X → X))
    · simp only [Function.update_of_ne hj]
      exact (measurable_pi_apply j).comp measurable_fst
  have hmap : ((Measure.pi R).prod (R i₀)).map
      (fun z : (ι → X) × X => Function.update z.1 i₀ z.2) = Measure.pi R := by
    apply (Measure.pi_eq (μ := R) ?_).symm
    intro A hA
    rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hA)]
    have he : (fun z : (ι → X) × X => Function.update z.1 i₀ z.2) ⁻¹'
        Set.univ.pi A =
        Set.univ.pi (Function.update A i₀ Set.univ) ×ˢ A i₀ := by
      ext z
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_prod]
      constructor
      · intro h
        refine ⟨?_, by simpa using h i₀⟩
        intro j
        by_cases hj : j = i₀
        · subst hj; simp
        · simpa only [Function.update_of_ne hj] using h j
      · rintro ⟨hctx, hi⟩ j
        by_cases hj : j = i₀
        · subst hj; simpa using hi
        · simpa only [Function.update_of_ne hj] using hctx j
    rw [he, Measure.prod_prod, Measure.pi_pi]
    have hAprod : (fun j => R j (Function.update A i₀ Set.univ j)) =
        Function.update (fun j => R j (A j)) i₀ 1 := by
      funext j
      by_cases hj : j = i₀
      · subst hj; simp
      · simp only [Function.update_of_ne hj]
    rw [hAprod, Finset.prod_update_of_mem (Finset.mem_univ i₀)]
    simpa only [Finset.sdiff_singleton_eq_erase, one_mul] using
      Finset.prod_erase_mul Finset.univ (fun j => R j (A j)) (Finset.mem_univ i₀)
  calc
    (∫⁻ x, g x ∂(Measure.pi R))
        = ∫⁻ x, g x ∂(((Measure.pi R).prod (R i₀)).map
            (fun z : (ι → X) × X => Function.update z.1 i₀ z.2)) := by rw [hmap]
    _ = ∫⁻ z, g (Function.update z.1 i₀ z.2) ∂((Measure.pi R).prod (R i₀)) :=
        lintegral_map hg hmeas
    _ = ∫⁻ y, (∫⁻ z, g (Function.update y i₀ z) ∂(R i₀)) ∂(Measure.pi R) :=
        lintegral_prod _ (hg.comp hmeas).aemeasurable
end FormalDP
end

end

section

/-! Actual joint-law transport for frozen finite partitions.
Manuscript: `eq:trans-frozen-cell-channel`, `lem:trans-partition-score-approx`. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace FormalDP
variable {n : ℕ} {X C Y : Type*} [MeasurableSpace X] [Fintype C] [MeasurableSpace C]
  [MeasurableSingletonClass C] [MeasurableSpace Y]

/-- The original joint experiment, observed through its finite label, is the
actual frozen-channel joint experiment. No output countability assumption is needed. -/
theorem cellChannel_joint_measurePreserving (P : Measure X) [IsProbabilityMeasure P]
    (q : Measure C) [IsProbabilityMeasure q] (R : C → Measure X)
    [∀ c, IsProbabilityMeasure (R c)] (f : X → C) (hf : Measurable f)
    (hmix : cellKernel R ∘ₘ q = P) (hsupport : ∀ c, ∀ᵐ x ∂R c, f x = c)
    (K : Kernel X Y) [IsMarkovKernel K] :
    MeasurePreserving (fun z : X × Y => (f z.1, z.2)) (P ⊗ₘ K)
      (q ⊗ₘ (K ∘ₖ cellKernel R)) := by
  classical
  have hm : Measurable (fun z : X × Y => (f z.1, z.2)) :=
    (hf.comp measurable_fst).prodMk measurable_snd
  refine ⟨hm, ?_⟩
  ext B hB
  rw [Measure.map_apply hm hB, Measure.compProd_apply (hB.preimage hm),
    Measure.compProd_apply hB]
  conv_rhs => rw [lintegral_fintype]
  have hg : Measurable (fun x => K x {y | (f x, y) ∈ B}) :=
    Kernel.measurable_kernel_prodMk_left (hB.preimage hm)
  calc
    _ = ∫⁻ x, K x {y | (f x, y) ∈ B}
        ∂(cellKernel R ∘ₘ q) := by
      rw [hmix]
      rfl
    _ = _ := by
      rw [Measure.lintegral_bind (Kernel.aemeasurable _) hg.aemeasurable, lintegral_fintype]
      apply Finset.sum_congr rfl
      intro c hc
      congr 1
      change (∫⁻ x, K x {y | (f x, y) ∈ B} ∂R c) =
        (K ∘ₖ cellKernel R) c {y | (c, y) ∈ B}
      rw [Kernel.comp_apply, Measure.bind_apply
        (show MeasurableSet {y | (c, y) ∈ B} from measurable_prodMk_left hB) (Kernel.aemeasurable _)]
      apply lintegral_congr_ae
      filter_upwards [hsupport c] with x hx
      rw [hx]

omit [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C] in
/-- Independent cell draws retain their entire label vector almost surely. -/
theorem cellDatasetKernel_labels (R : C → Measure X) [∀ c, IsProbabilityMeasure (R c)]
    (f : X → C) (hs : ∀ c, ∀ᵐ x ∂R c, f x = c) (c : Dataset C n) :
    ∀ᵐ S ∂Measure.pi (fun i => R (c i)), (fun i => f (S i)) = c := by
  have h (i : Fin n) : ∀ᵐ S ∂Measure.pi (fun i => R (c i)), f (S i) = c i :=
    (measurePreserving_eval (fun i : Fin n => R (c i)) i).quasiMeasurePreserving.ae
      (hs (c i))
  filter_upwards [Filter.eventually_all.mpr h] with S hS
  exact funext hS

 theorem pi_update_replace {n : ℕ} (ν : Fin n → Measure X) (R : Measure X) [IsProbabilityMeasure R]
    [hν : ∀ i : Fin n, IsProbabilityMeasure (ν i)] (i : Fin n) :
    ((Measure.pi ν).prod R).map
      (fun z : Dataset X n × X => Function.update z.1 i z.2) =
      Measure.pi (Function.update ν i R) := by
  classical
  have hmeas : Measurable
      (fun z : Dataset X n × X => Function.update z.1 i z.2) := by
    apply measurable_pi_lambda
    intro j
    by_cases hj : j = i
    · subst j
      simpa using (measurable_snd : Measurable (Prod.snd : Dataset X n × X → X))
    · simp only [Function.update_of_ne hj]
      exact (measurable_pi_apply j).comp measurable_fst
  letI : ∀ j : Fin n, IsProbabilityMeasure (Function.update ν i R j) := by
    intro j
    by_cases hj : j = i
    · subst j; simpa
    · simp only [Function.update_of_ne hj]
      infer_instance
  apply (Measure.pi_eq (μ := Function.update ν i R) ?_).symm
  intro A hA
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hA)]
  have he : (fun z : Dataset X n × X => Function.update z.1 i z.2) ⁻¹'
      Set.univ.pi A =
      Set.univ.pi (Function.update A i Set.univ) ×ˢ A i := by
    ext z
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_prod]
    constructor
    · intro h
      refine ⟨?_, by simpa using h i⟩
      intro j
      by_cases hj : j = i
      · subst j; simp
      · simpa only [Function.update_of_ne hj] using h j
    · rintro ⟨hctx, hi⟩ j
      by_cases hj : j = i
      · subst j; simpa using hi
      · simpa only [Function.update_of_ne hj] using hctx j
  rw [he, Measure.prod_prod, Measure.pi_pi]
  have hprod : (fun j => (Function.update ν i R) j (A j)) =
      Function.update (fun j => ν j (A j)) i (R (A i)) := by
    funext j
    by_cases hj : j = i
    · subst j; simp
    · simp only [Function.update_of_ne hj]
  rw [hprod]
  have hAprod : (fun j => ν j (Function.update A i Set.univ j)) =
      Function.update (fun j => ν j (A j)) i 1 := by
    funext j
    by_cases hj : j = i
    · subst j
      simp
    · simp only [Function.update_of_ne hj]
  rw [hAprod, Finset.prod_update_of_mem (Finset.mem_univ i)]
  rw [Finset.prod_update_of_mem (Finset.mem_univ i)]
  simp only [one_mul]
  ac_rfl

def mixedIIDLaw (P Q : Measure X) (k n : ℕ) : Measure (Dataset X n) :=
  Measure.pi (fun j : Fin n => if j.val < k then P else Q)

instance mixedIIDLaw_isProbability (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (k n : ℕ) :
    IsProbabilityMeasure (mixedIIDLaw P Q k n) := by
  unfold mixedIIDLaw
  letI : ∀ j : Fin n, IsProbabilityMeasure (if j.val < k then P else Q) := by
    intro j
    split <;> infer_instance
  infer_instance

theorem mixedIIDLaw_update {P Q : Measure X} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {k n : ℕ} (hk : k < n) :
    ((mixedIIDLaw P Q k n).prod P).map
      (fun z : Dataset X n × X => Function.update z.1 ⟨k, hk⟩ z.2) =
      mixedIIDLaw P Q (k + 1) n := by
  let i : Fin n := ⟨k, hk⟩
  let ν : Fin n → Measure X := fun j => if j.val < k then P else Q
  have hbase : mixedIIDLaw P Q k n = Measure.pi ν := rfl
  have hreplace := pi_update_replace ν P i
  have hν : Function.update ν i P =
      (fun j : Fin n => if j.val < k + 1 then P else Q) := by
    funext j
    by_cases hji : j = i
    · subst j
      simp [ν, i]
    · by_cases hjk : j.val < k
      · simp only [ν, Function.update_of_ne hji, if_pos hjk, if_pos (Nat.lt_succ_of_lt hjk)]
      · have hkj : k < j.val := by
          have hle : k ≤ j.val := Nat.le_of_not_gt hjk
          have hne : j.val ≠ k := by
            intro he
            apply hji
            apply Fin.ext
            simpa [i] using he
          exact Nat.lt_of_le_of_ne hle (Ne.symm hne)
        have hj_succ : ¬ j.val < k + 1 := by omega
        simp only [ν, Function.update_of_ne hji, if_neg hjk, if_neg hj_succ]
  simpa [mixedIIDLaw, hbase, i, hν] using hreplace

end FormalDP
end

end

section

/-! Sensitivity of a bounded empirical statistic, independently of the noise mechanism.
The empty dataset case is included and has no adjacent pairs. -/
noncomputable section
open MeasureTheory
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {d n : ℕ}

/-- Global record-replacement sensitivity is at most 1/n. -/
theorem empiricalMean_adjacent_sensitivity (Φ : UnitDiameterStatistic X (E d))
    {S T : Dataset X n} (hST : Adjacent S T) :
    ‖empiricalMean Φ n S - empiricalMean Φ n T‖ ≤ (n : ℝ)⁻¹ := by
  obtain ⟨i, _, hrest⟩ := hST
  rw [empiricalMean_sub_of_agree_off Φ S T i hrest, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  simpa using mul_le_mul_of_nonneg_left (Φ.diameter_le (S i) (T i))
    (inv_nonneg.mpr (Nat.cast_nonneg n))

theorem empiricalMean_atMostOneChange_sensitivity (Φ : UnitDiameterStatistic X (E d))
    {S T : Dataset X n} (hST : AtMostOneChange S T) :
    ‖empiricalMean Φ n S - empiricalMean Φ n T‖ ≤ (n : ℝ)⁻¹ := by
  rcases (atMostOneChange_iff S T).mp hST with rfl | ha
  · simp
  · exact empiricalMean_adjacent_sensitivity Φ ha
end FormalDP
end

end
