import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-!
# Countable projective probability kernels

A projective family of finite-coordinate probability laws on standard Borel
spaces has a unique law on the full countable product. We construct it by
disintegrating successive prefix laws and applying Ionescu--Tulcea. Coordinate
nonemptiness follows from the supplied probability laws; it is not assumed.

For a family of Markov kernels, pointwise extensions are measurable in the input:
finite-cylinder probabilities are the given measurable marginals, and a pi-lambda
argument extends measurability to all product-measurable events. The input space
is arbitrary. Standard Borel conditions are on the output coordinates only.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset Preorder
open scoped ENNReal ProbabilityTheory
namespace FormalDP
variable {Z : ℕ → Type*} [∀ n, MeasurableSpace (Z n)]
  [∀ n, StandardBorelSpace (Z n)]

/-- Construct the full probability law from all compatible finite marginals. -/
theorem exists_projective_probability_measure
    (P : (I : Finset ℕ) → Measure (Π i : I, Z i))
    [∀ I, IsProbabilityMeasure (P I)] (hP : IsProjectiveMeasureFamily P) :
    ∃ μ : Measure (Π n, Z n), IsProbabilityMeasure μ ∧ IsProjectiveLimit μ P := by
  haveI : ∀ n, Nonempty (Z n) := fun n => by
    have h := nonempty_of_isProbabilityMeasure (P (Iic n))
    exact ⟨(Classical.choice h) ⟨n, mem_Iic.mpr le_rfl⟩⟩
  let e (n : ℕ) := MeasurableEquiv.IicProdIoc (X := Z) (Nat.le_succ n)
  let ρ (n : ℕ) := (P (Iic (n + 1))).map (e n).symm
  haveI : ∀ n, IsProbabilityMeasure (ρ n) := fun n =>
    Measure.isProbabilityMeasure_map (e n).symm.measurable.aemeasurable
  have hfst (n : ℕ) : (ρ n).fst = P (Iic n) := by
    rw [Measure.fst, show ρ n = _ from rfl, Measure.map_map measurable_fst (e n).symm.measurable]
    exact (hP (Iic (n + 1)) (Iic n) (Iic_subset_Iic.mpr (Nat.le_succ n))).symm
  let κ (n : ℕ) := (ρ n).condKernel.map (MeasurableEquiv.piSingleton (X := Z) n).symm
  haveI : ∀ n, IsMarkovKernel (κ n) := fun n =>
    Kernel.IsMarkovKernel.map _ (MeasurableEquiv.piSingleton n).symm.measurable
  have hκ (n : ℕ) : (κ n).map (MeasurableEquiv.piSingleton n) = (ρ n).condKernel := by
    rw [show κ n = _ from rfl, ← Kernel.map_comp_right _
      (MeasurableEquiv.piSingleton n).symm.measurable (MeasurableEquiv.piSingleton n).measurable]
    simp
  have hstep (n : ℕ) : Kernel.partialTraj κ n (n + 1) ∘ₘ P (Iic n) = P (Iic (n + 1)) := by
    rw [Kernel.partialTraj_succ_self, hκ,
      ← Measure.map_comp _ _ measurable_IicProdIoc, ← Measure.compProd_eq_comp_prod,
      ← hfst, Measure.disintegrate]
    change ((P (Iic (n + 1))).map (e n).symm).map (e n) = _
    rw [Measure.map_map (e n).measurable (e n).symm.measurable]
    simp
  have hpartial (n : ℕ) : Kernel.partialTraj κ 0 n ∘ₘ P (Iic 0) = P (Iic n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Kernel.partialTraj_succ_eq_comp (Nat.zero_le n), ← Measure.comp_assoc, ih, hstep]
  refine ⟨Kernel.traj κ 0 ∘ₘ P (Iic 0), inferInstance, ?_⟩
  apply (isProjectiveLimit_nat_iff hP _).mpr
  intro n
  rw [Measure.map_comp _ _ (measurable_frestrictLe n), Kernel.traj_map_frestrictLe]
  exact hpartial n


/-- Compatible probability kernels admit one measurable full kernel, with no
countability or topology assumption on their input space. -/
theorem exists_projective_probability_kernel
    {D : Type*} [MeasurableSpace D]
    (P : (I : Finset ℕ) → Kernel D (Π i : I, Z i))
    [∀ I, IsMarkovKernel (P I)]
    (hP : ∀ a, IsProjectiveMeasureFamily (fun I => P I a)) :
    ∃ K : Kernel D (Π n, Z n), IsMarkovKernel K ∧
      ∀ I, K.map I.restrict = P I := by
  let μ (a : D) := (exists_projective_probability_measure (fun I => P I a) (hP a)).choose
  have hμ (a : D) : IsProbabilityMeasure (μ a) ∧
      IsProjectiveLimit (μ a) (fun I => P I a) :=
    (exists_projective_probability_measure (fun I => P I a) (hP a)).choose_spec
  letI : ∀ a, IsProbabilityMeasure (μ a) := fun a => (hμ a).1
  have hm : Measurable μ := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    induction s, hs using MeasurableSpace.induction_on_inter
      generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders with
    | empty => simp
    | basic s hs =>
      obtain ⟨I, A, hA, rfl⟩ := (mem_measurableCylinders s).mp hs
      have hc (a : D) : μ a (cylinder I A) = P I a A :=
        (hμ a).2.measure_cylinder I hA
      simp_rw [hc]
      exact (P I).measurable_coe hA
    | compl s hs ih =>
      simp_rw [measure_compl hs (measure_ne_top _ _), measure_univ]
      exact measurable_const.sub ih
    | iUnion f hd hf ih =>
      simp_rw [measure_iUnion hd hf]
      exact Measurable.tsum ih
  let K : Kernel D (Π n, Z n) := ⟨μ, hm⟩
  refine ⟨K, ⟨fun a => (hμ a).1⟩, ?_⟩
  intro I
  ext a : 1
  rw [Kernel.map_apply _ (Finset.measurable_restrict I)]
  exact (hμ a).2 I

/-- The full Markov kernel constructed from the projective family. -/
def projectiveLimitKernel
    {D : Type*} [MeasurableSpace D]
    (P : (I : Finset ℕ) → Kernel D (Π i : I, Z i))
    [∀ I, IsMarkovKernel (P I)]
    (hP : ∀ a, IsProjectiveMeasureFamily (fun I => P I a)) :
    Kernel D (Π n, Z n) := (exists_projective_probability_kernel P hP).choose

instance projectiveLimitKernel_markov
    {D : Type*} [MeasurableSpace D]
    (P : (I : Finset ℕ) → Kernel D (Π i : I, Z i))
    [∀ I, IsMarkovKernel (P I)]
    (hP : ∀ a, IsProjectiveMeasureFamily (fun I => P I a)) :
    IsMarkovKernel (projectiveLimitKernel P hP) :=
  (exists_projective_probability_kernel P hP).choose_spec.1

/-- Every supplied marginal is preserved as an equality of kernels. -/
theorem projectiveLimitKernel_map
    {D : Type*} [MeasurableSpace D]
    (P : (I : Finset ℕ) → Kernel D (Π i : I, Z i))
    [∀ I, IsMarkovKernel (P I)]
    (hP : ∀ a, IsProjectiveMeasureFamily (fun I => P I a)) (I : Finset ℕ) :
    (projectiveLimitKernel P hP).map I.restrict = P I :=
  (exists_projective_probability_kernel P hP).choose_spec.2 I

/-- The pointwise law satisfies the original projective-limit specification. -/
theorem projectiveLimitKernel_isProjectiveLimit
    {D : Type*} [MeasurableSpace D]
    (P : (I : Finset ℕ) → Kernel D (Π i : I, Z i))
    [∀ I, IsMarkovKernel (P I)]
    (hP : ∀ a, IsProjectiveMeasureFamily (fun I => P I a)) (a : D) :
    IsProjectiveLimit (projectiveLimitKernel P hP a) (fun I => P I a) := by
  intro I
  rw [← Kernel.map_apply _ (Finset.measurable_restrict I), projectiveLimitKernel_map]

/-- The full kernel is uniquely determined by all supplied finite marginals. -/
theorem projectiveLimitKernel_unique
    {D : Type*} [MeasurableSpace D]
    (P : (I : Finset ℕ) → Kernel D (Π i : I, Z i))
    [∀ I, IsMarkovKernel (P I)]
    (hP : ∀ a, IsProjectiveMeasureFamily (fun I => P I a))
    (K : Kernel D (Π n, Z n))
    (hK : ∀ I, K.map I.restrict = P I) :
    K = projectiveLimitKernel P hP := by
  ext a : 1
  apply IsProjectiveLimit.unique (P := fun I => P I a) _
    (projectiveLimitKernel_isProjectiveLimit P hP a)
  intro I
  rw [← Kernel.map_apply _ (Finset.measurable_restrict I), hK]

end FormalDP
