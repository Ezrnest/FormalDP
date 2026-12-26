import FormalDP.Privacy.ApproximateDPComposition
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.SetAlgebra
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Infinite numerical budgets for approximate DP

This file records the numerical limit of the finite affine budget recursion.
The `InfiniteTranscript` interface keeps the limiting kernel explicit: this file
proves its projective cylinder consequences and, by finite-measure density of the
cylinder algebra, closes the event inequality on the full product σ-algebra.
Constructing that kernel from conditional stages remains a separate interface.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace FormalDP

/-- Measurable cylinders form an algebra of sets.  This is the finite-measure
   approximation interface used to pass affine event inequalities from
   cylinders to the full product σ-algebra. -/
lemma measurableCylinders_isSetAlgebra {ι : Type*} {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] :
    IsSetAlgebra (measurableCylinders α) where
  empty_mem := empty_mem_measurableCylinders α
  compl_mem := fun _ => compl_mem_measurableCylinders
  union_mem := fun _ _ => union_mem_measurableCylinders

/-- A finite-measure affine event inequality on an algebra extends to every
   measurable event.  The proof uses symmetric-difference density and keeps the
   additive defect unchanged by letting the approximation error tend to zero. -/
lemma measure_affine_le_of_measureDense
    {Ω : Type*} [MeasurableSpace Ω]
    {μ ν : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {C : Set (Set Ω)}
    (hC : (μ + ν).MeasureDense C)
    {c d : ℝ≥0∞} (hc : c ≠ ∞)
    {A : Set Ω} (hA : MeasurableSet A)
    (hbound : ∀ B ∈ C, μ B ≤ c * ν B + d) :
    μ A ≤ c * ν A + d := by
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε htop
  let b : ℝ≥0∞ := c + 1
  have hb : b ≠ ∞ := by simp [b, hc]
  have hbpos : 0 < b := by simp [b]
  have hεtop : (ε : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  have hεzero : (ε : ℝ≥0∞) ≠ 0 := by exact_mod_cast hε.ne'
  have hεreal : 0 < ε.toReal := ENNReal.toReal_pos hεzero hεtop
  let r : ℝ := ε.toReal / b.toReal
  have hr : 0 < r := div_pos hεreal (ENNReal.toReal_pos hbpos.ne' hb)
  obtain ⟨B, hB, hsymm⟩ := hC.approx A hA (measure_ne_top _ _) r hr
  have hμsymm : μ (symmDiff A B) ≤ ENNReal.ofReal r := by
    calc
      μ (symmDiff A B) ≤ (μ + ν) (symmDiff A B) :=
        Measure.le_add_right (μ := μ) (ν := μ) (ν' := ν) le_rfl _
      _ ≤ ENNReal.ofReal r := hsymm.le
  have hνsymm : ν (symmDiff A B) ≤ ENNReal.ofReal r := by
    calc
      ν (symmDiff A B) ≤ (μ + ν) (symmDiff A B) :=
        Measure.le_add_left (μ := ν) (ν := ν) (ν' := μ) le_rfl _
      _ ≤ ENNReal.ofReal r := hsymm.le
  have hμA : μ A ≤ μ B + μ (symmDiff A B) := by
    apply le_trans (measure_mono ?_) (measure_union_le _ _)
    intro x hx
    by_cases h : x ∈ B
    · exact Or.inl h
    · exact Or.inr (Set.mem_symmDiff.mpr (Or.inl ⟨hx, h⟩))
  have hνB : ν B ≤ ν A + ν (symmDiff A B) := by
    apply le_trans (measure_mono ?_) (measure_union_le _ _)
    intro x hx
    by_cases h : x ∈ A
    · exact Or.inl h
    · exact Or.inr (Set.mem_symmDiff.mpr (Or.inr ⟨hx, h⟩))
  calc
    μ A ≤ μ B + μ (symmDiff A B) := hμA
    _ ≤ (c * ν B + d) + ENNReal.ofReal r := by
      exact add_le_add (hbound B hB) hμsymm
    _ ≤ c * (ν A + ENNReal.ofReal r) + d + ENNReal.ofReal r := by
      gcongr
      exact hνB.trans (by simpa [add_comm] using add_le_add_left hνsymm (ν A))
    _ = (c * ν A + d) + (c + 1) * ENNReal.ofReal r := by
      simp [mul_add, add_mul, mul_comm, mul_left_comm, mul_assoc,
        add_comm, add_left_comm, add_assoc]
    _ ≤ (c * ν A + d) + ε := by
      gcongr
      have hcoef : (c + 1) * ENNReal.ofReal r ≤ (ε : ℝ≥0∞) := by
        change b * ENNReal.ofReal r ≤ (ε : ℝ≥0∞)
        rw [← ENNReal.ofReal_toReal hεtop]
        rw [← ENNReal.ofReal_toReal hb]
        rw [← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        dsimp [r, b]
        rw [ENNReal.toReal_add]
        · simp only [ENNReal.toReal_one]
          have hden : c.toReal + 1 ≠ 0 := by positivity
          field_simp [hden]
          exact le_rfl
        · exact hc
        · exact ENNReal.coe_ne_top
      exact hcoef

/-! ### Infinite transcript cylinder interface -/

/-
An infinite protocol has a law on the dependent product of all stage
outputs.  The finite-dimensional laws are kept as an explicit field.  This
is deliberately an interface rather than a construction: Ionescu--Tulcea
constructs such a kernel from compatible conditional kernels, while the DP
argument below only needs the displayed marginal identity.
-/

/-- A Markov kernel on an infinite dependent transcript together with all of
its finite-coordinate marginals.  The `prefix_map` field is the exact
projective compatibility needed to transfer finite-dimensional privacy to
cylinder events. -/
structure InfiniteTranscript {X : Type*} [MeasurableSpace X] {n : ℕ}
    (Z : ℕ → Type*) [∀ j, MeasurableSpace (Z j)] where
  kernel : Kernel (Dataset X n) (Π j, Z j)
  markov : IsMarkovKernel kernel
  marginal : (s : Finset ℕ) → Kernel (Dataset X n) (Π i : s, Z i)
  marginal_map : ∀ s, kernel.map s.restrict = marginal s

namespace InfiniteTranscript

variable {X : Type*} [MeasurableSpace X] {n : ℕ}
  {Z : ℕ → Type*} [∀ j, MeasurableSpace (Z j)]

/-- Package an externally supplied full Markov kernel and its finite
coordinate maps as an `InfiniteTranscript`.  The full kernel is an input to
this constructor: no existence theorem for projective limits is used.  The
map identities are the only compatibility data needed by the downstream
cylinder arguments. -/
def ofSuppliedProjectiveLimit
    (K : Kernel (Dataset X n) (Π j, Z j))
    (hK : IsMarkovKernel K)
    (marginal : (s : Finset ℕ) → Kernel (Dataset X n) (Π i : s, Z i))
    (hmarginal : ∀ s, K.map s.restrict = marginal s) :
    InfiniteTranscript (X := X) (n := n) Z where
  kernel := K
  markov := hK
  marginal := marginal
  marginal_map := hmarginal

/-- The finite-coordinate kernels of an infinite transcript are projective.

This is the compatibility condition needed by a projective-limit construction:
the marginal on a smaller finite coordinate set is the pushforward of the
marginal on any larger finite coordinate set.  It follows directly from the
single infinite kernel carried by `T`; no existence or uniqueness of a
projective limit is asserted here. -/
theorem marginal_isProjectiveMeasureFamily
    (T : InfiniteTranscript (X := X) (n := n) Z) (S : Dataset X n) :
    IsProjectiveMeasureFamily (fun s : Finset ℕ => T.marginal s S) := by
  intro I J hJI
  change T.marginal J S = Measure.map (Finset.restrict₂ hJI) (T.marginal I S)
  rw [← T.marginal_map J, ← T.marginal_map I]
  rw [← Kernel.map_apply (T.kernel.map I.restrict)
    (Finset.measurable_restrict₂ hJI) S]
  rw [← Kernel.map_comp_right T.kernel (Finset.measurable_restrict I)
    (Finset.measurable_restrict₂ hJI)]
  rw [Finset.restrict₂_comp_restrict]

/- The supplied finite marginals are projective once their map to the
   external full kernel is given.  This records the consistency consequence
   without asserting that such a full kernel can be constructed from the
   marginals alone. -/
theorem ofSuppliedProjectiveLimit_marginal_isProjectiveMeasureFamily
    (K : Kernel (Dataset X n) (Π j, Z j))
    (hK : IsMarkovKernel K)
    (marginal : (s : Finset ℕ) → Kernel (Dataset X n) (Π i : s, Z i))
    (hmarginal : ∀ s, K.map s.restrict = marginal s)
    (S : Dataset X n) :
    IsProjectiveMeasureFamily (fun s : Finset ℕ => marginal s S) := by
  exact InfiniteTranscript.marginal_isProjectiveMeasureFamily
    (ofSuppliedProjectiveLimit K hK marginal hmarginal) S

/- The measure-family statement above is useful for a fixed dataset.  The
   kernel-level equality is the form needed when the projective family is
   subsequently compared at several inputs or fed to another kernel. -/
theorem marginal_map_restrict₂
    (T : InfiniteTranscript (X := X) (n := n) Z)
    {I J : Finset ℕ} (hJI : J ⊆ I) :
    (T.marginal I).map (Finset.restrict₂ hJI) = T.marginal J := by
  rw [← T.marginal_map J, ← T.marginal_map I]
  rw [← Kernel.map_comp_right T.kernel (Finset.measurable_restrict I)
    (Finset.measurable_restrict₂ hJI)]
  rw [Finset.restrict₂_comp_restrict]

/- In particular, the canonical range-indexed prefixes form a projective
   subsystem.  Keeping this named bridge avoids repeatedly reconstructing the
   dependent `Finset.range` inclusion at adaptive-prefix call sites. -/
theorem marginal_prefix_map
    (T : InfiniteTranscript (X := X) (n := n) Z) {m k : ℕ} (hmk : m ≤ k) :
    (T.marginal (Finset.range k)).map
        (Finset.restrict₂ (Finset.range_mono hmk)) =
      T.marginal (Finset.range m) := by
  exact marginal_map_restrict₂ T (Finset.range_mono hmk)

/-- The exact finite-cylinder DP consequence of a projective transcript
interface.  It applies to every measurable cylinder, with an arbitrary input
relation and common `(ε,δ)` budget.  No extension from cylinders to the full
product sigma-algebra is claimed here; that is the remaining infinite-event
step in the manuscript formalization. -/
theorem isApproxDP_on_cylinder
    (T : InfiniteTranscript (X := X) (n := n) Z)
    {R : Dataset X n → Dataset X n → Prop} {ε δ : ℝ}
    (hmarginal : ∀ s, IsApproxDPKernel (T.marginal s) R ε δ)
    {S U : Dataset X n} (hSU : R S U)
    {A : Set (Π j, Z j)} (hA : A ∈ measurableCylinders Z) :
    T.kernel S A ≤ approxDPFactor ε * T.kernel U A + approxDPDefect δ := by
  obtain ⟨s, B, hB, rfl⟩ := (mem_measurableCylinders A).1 hA
  have hmapS : T.kernel.map s.restrict S B = T.marginal s S B := by
    rw [T.marginal_map s]
  have hmapU : T.kernel.map s.restrict U B = T.marginal s U B := by
    rw [T.marginal_map s]
  change T.kernel S (s.restrict ⁻¹' B) ≤
    approxDPFactor ε * T.kernel U (s.restrict ⁻¹' B) + approxDPDefect δ
  rw [← Measure.map_apply (Finset.measurable_restrict s) hB,
    ← Measure.map_apply (Finset.measurable_restrict s) hB,
    ← Kernel.map_apply T.kernel (Finset.measurable_restrict s) S,
    ← Kernel.map_apply T.kernel (Finset.measurable_restrict s) U]
  rw [hmapS, hmapU]
  exact hmarginal s S U hSU B hB

/-- Finite-cylinder privacy extends to every measurable event of an explicit
   infinite transcript.  The only extension input is the finite probability
   measure supplied by `T.markov`; the cylinder algebra is measure-dense for
   its sum by `generateFrom_measurableCylinders`.  No projective-limit kernel
   is constructed by this theorem. -/
theorem isApproxDP_of_cylinder
    (T : InfiniteTranscript (X := X) (n := n) Z)
    {R : Dataset X n → Dataset X n → Prop} {ε δ : ℝ}
    (hmarginal : ∀ s, IsApproxDPKernel (T.marginal s) R ε δ) :
    IsApproxDPKernel T.kernel R ε δ := by
  letI : IsMarkovKernel T.kernel := T.markov
  intro S U hSU A hA
  have hDense : (T.kernel S + T.kernel U).MeasureDense (measurableCylinders Z) :=
    Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite
      (T.kernel S + T.kernel U) measurableCylinders_isSetAlgebra
      generateFrom_measurableCylinders.symm
  exact measure_affine_le_of_measureDense
    (μ := T.kernel S) (ν := T.kernel U) (C := measurableCylinders Z)
    (c := approxDPFactor ε) (d := approxDPDefect δ)
    hDense (by simp [approxDPFactor]) hA
    (fun B hB => isApproxDP_on_cylinder T hmarginal hSU hB)

/-!
The cylinder estimate extends along a supplied monotone approximation.  This
is the exact measurable-event bridge available without adding a topology or
a countable-generation hypothesis on the coordinate spaces: the event must
be exhibited as an increasing union of measurable finite cylinders.  The
proof uses continuity from below of each output measure and closedness of the
affine order relation on `ℝ≥0∞`; it does not silently construct a projective
limit or claim that every product-measurable event has such an approximation.
-/
theorem isApproxDP_on_measurable_of_monotone_cylinder_approximation
    (T : InfiniteTranscript (X := X) (n := n) Z)
    {R : Dataset X n → Dataset X n → Prop} {ε δ : ℝ}
    (hmarginal : ∀ s, IsApproxDPKernel (T.marginal s) R ε δ)
    {S U : Dataset X n} (hSU : R S U)
    {A : Set (Π j, Z j)} (_hA : MeasurableSet A)
    (C : ℕ → Set (Π j, Z j))
    (hC : ∀ k, C k ∈ measurableCylinders Z)
    (hmono : Monotone C)
    (hUnion : ⋃ k, C k = A) :
    T.kernel S A ≤ approxDPFactor ε * T.kernel U A + approxDPDefect δ := by
  have hS : Tendsto (fun k => T.kernel S (C k)) atTop
      (𝓝 (T.kernel S A)) := by
    have h := tendsto_measure_iUnion_atTop (μ := T.kernel S) hmono
    rw [hUnion] at h
    simpa [Function.comp_def] using h
  have hU : Tendsto (fun k => T.kernel U (C k)) atTop
      (𝓝 (T.kernel U A)) := by
    have h := tendsto_measure_iUnion_atTop (μ := T.kernel U) hmono
    rw [hUnion] at h
    simpa [Function.comp_def] using h
  have hcoef : approxDPFactor ε ≠ ∞ := by
    simp [approxDPFactor]
  have hprod : Tendsto
      (fun k => approxDPFactor ε * T.kernel U (C k)) atTop
      (𝓝 (approxDPFactor ε * T.kernel U A)) := by
    exact ENNReal.Tendsto.const_mul hU (Or.inr hcoef)
  have hR : Tendsto
      (fun k => approxDPFactor ε * T.kernel U (C k) + approxDPDefect δ) atTop
      (𝓝 (approxDPFactor ε * T.kernel U A + approxDPDefect δ)) := by
    exact hprod.add tendsto_const_nhds
  have hpair : Tendsto
      (fun k => (T.kernel S (C k),
        approxDPFactor ε * T.kernel U (C k) + approxDPDefect δ)) atTop
      (𝓝 (T.kernel S A,
        approxDPFactor ε * T.kernel U A + approxDPDefect δ)) :=
    hS.prodMk_nhds hR
  have hclosed : IsClosed {p : ℝ≥0∞ × ℝ≥0∞ | p.1 ≤ p.2} :=
    isClosed_le continuous_fst continuous_snd
  apply hclosed.mem_of_tendsto hpair
  exact Eventually.of_forall (fun k =>
    isApproxDP_on_cylinder T hmarginal hSU (hC k))

/-!
The preceding result is pointwise in the target event.  The following wrapper
packages the exact extra hypothesis needed to recover a full kernel-level DP
statement: every measurable event must be supplied with an increasing
finite-cylinder approximation.  This is deliberately an assumption on the
measurable space, rather than an automatic claim about arbitrary dependent
products.
-/

/-- Finite-cylinder privacy extends to the full transcript kernel when every
measurable event has an increasing measurable finite-cylinder approximation.
The generator hypothesis is explicit; no product sigma-algebra generation or
projective-limit construction is inferred by this theorem. -/
theorem isApproxDP_of_measurable_cylinder_approximation
    (T : InfiniteTranscript (X := X) (n := n) Z)
    {R : Dataset X n → Dataset X n → Prop} {ε δ : ℝ}
    (hmarginal : ∀ s, IsApproxDPKernel (T.marginal s) R ε δ)
    (hgen : ∀ A : Set (Π j, Z j), MeasurableSet A →
      ∃ C : ℕ → Set (Π j, Z j),
        (∀ k, C k ∈ measurableCylinders Z) ∧ Monotone C ∧
          ⋃ k, C k = A) :
    IsApproxDPKernel T.kernel R ε δ := by
  intro S U hSU A hA
  obtain ⟨C, hC, hmono, hUnion⟩ := hgen A hA
  exact isApproxDP_on_measurable_of_monotone_cylinder_approximation
    T hmarginal hSU hA C hC hmono hUnion

/-!
### A varying-prefix budget bridge

The common-envelope theorem above is convenient when all finite prefixes share
one budget.  In an asymptotic adaptive construction the `k`-th prefix often
has its own budget, converging only in the limit.  The following result keeps
the indexing discipline explicit: the `k`-th approximating event must be a
measurable cylinder over `Finset.range k`.  This prevents a hidden
reindexing of finite cylinders from being mistaken for convergence of the
privacy budgets.
-/

/-- A monotone canonical-prefix approximation transfers convergent
prefix-specific approximate-DP budgets to its limiting event.  The proof
passes the event inequality and the two budget coordinates through their
limits; it does not construct a projective-limit kernel. -/
theorem isApproxDP_on_measurable_of_monotone_cylinder_prefix_budget_tendsto
    (T : InfiniteTranscript (X := X) (n := n) Z)
    {R : Dataset X n → Dataset X n → Prop}
    {εlim δlim : ℝ} (ε δ : ℕ → ℝ)
    (hmarginal : ∀ k, IsApproxDPKernel (T.marginal (Finset.range k)) R
      (ε k) (δ k))
    (hε : Tendsto ε atTop (𝓝 εlim))
    (hδ : Tendsto δ atTop (𝓝 δlim))
    {S U : Dataset X n} (hSU : R S U)
    {A : Set (Π j, Z j)} (_hA : MeasurableSet A)
    (C : ℕ → Set (Π j, Z j))
    (hC : ∀ k, ∃ B : Set (Π i : Finset.range k, Z i),
      MeasurableSet B ∧ C k = (Finset.range k).restrict ⁻¹' B)
    (hmono : Monotone C)
    (hUnion : ⋃ k, C k = A) :
    T.kernel S A ≤ approxDPFactor εlim * T.kernel U A +
      approxDPDefect δlim := by
  letI : IsMarkovKernel T.kernel := T.markov
  have hS : Tendsto (fun k => T.kernel S (C k)) atTop
      (𝓝 (T.kernel S A)) := by
    have h := tendsto_measure_iUnion_atTop (μ := T.kernel S) hmono
    rw [hUnion] at h
    simpa [Function.comp_def] using h
  have hU : Tendsto (fun k => T.kernel U (C k)) atTop
      (𝓝 (T.kernel U A)) := by
    have h := tendsto_measure_iUnion_atTop (μ := T.kernel U) hmono
    rw [hUnion] at h
    simpa [Function.comp_def] using h
  have hεfactor : Tendsto (fun k => approxDPFactor (ε k)) atTop
      (𝓝 (approxDPFactor εlim)) := by
    change Tendsto (ENNReal.ofReal ∘ Real.exp ∘ ε) atTop
      (𝓝 (ENNReal.ofReal (Real.exp εlim)))
    exact (ENNReal.continuous_ofReal.tendsto _).comp
      ((Real.continuous_exp.tendsto _).comp hε)
  have hδdefect : Tendsto (fun k => approxDPDefect (δ k)) atTop
      (𝓝 (approxDPDefect δlim)) := by
    change Tendsto (ENNReal.ofReal ∘ δ) atTop
      (𝓝 (ENNReal.ofReal δlim))
    exact (ENNReal.continuous_ofReal.tendsto _).comp hδ
  have hprod : Tendsto
      (fun k => approxDPFactor (ε k) * T.kernel U (C k)) atTop
      (𝓝 (approxDPFactor εlim * T.kernel U A)) := by
    have hm := ENNReal.tendsto_mul (a := approxDPFactor εlim)
      (b := T.kernel U A) (Or.inr (measure_ne_top _ _))
      (Or.inr ENNReal.ofReal_ne_top)
    exact hm.comp (hεfactor.prodMk_nhds hU)
  have hR : Tendsto
      (fun k => approxDPFactor (ε k) * T.kernel U (C k) +
        approxDPDefect (δ k)) atTop
      (𝓝 (approxDPFactor εlim * T.kernel U A +
        approxDPDefect δlim)) := hprod.add hδdefect
  have hpair : Tendsto
      (fun k => (T.kernel S (C k),
        approxDPFactor (ε k) * T.kernel U (C k) +
          approxDPDefect (δ k))) atTop
      (𝓝 (T.kernel S A,
        approxDPFactor εlim * T.kernel U A +
          approxDPDefect δlim)) := hS.prodMk_nhds hR
  have hclosed : IsClosed {p : ℝ≥0∞ × ℝ≥0∞ | p.1 ≤ p.2} :=
    isClosed_le continuous_fst continuous_snd
  apply hclosed.mem_of_tendsto hpair
  exact Eventually.of_forall (fun k => by
    obtain ⟨B, hB, hCB⟩ := hC k
    rw [hCB]
    have hSmap : T.kernel S ((Finset.range k).restrict ⁻¹' B) =
        T.marginal (Finset.range k) S B := by
      rw [← Measure.map_apply
          (Finset.measurable_restrict (Finset.range k)) hB,
        ← Kernel.map_apply T.kernel
          (Finset.measurable_restrict (Finset.range k)) S,
        T.marginal_map (Finset.range k)]
    have hUmap : T.kernel U ((Finset.range k).restrict ⁻¹' B) =
        T.marginal (Finset.range k) U B := by
      rw [← Measure.map_apply
          (Finset.measurable_restrict (Finset.range k)) hB,
        ← Kernel.map_apply T.kernel
          (Finset.measurable_restrict (Finset.range k)) U,
        T.marginal_map (Finset.range k)]
    calc
      T.kernel S ((Finset.range k).restrict ⁻¹' B) =
          T.marginal (Finset.range k) S B := hSmap
      _ ≤ approxDPFactor (ε k) * T.marginal (Finset.range k) U B +
          approxDPDefect (δ k) := hmarginal k S U hSU B hB
      _ = approxDPFactor (ε k) *
          T.kernel U ((Finset.range k).restrict ⁻¹' B) +
          approxDPDefect (δ k) := by rw [hUmap])

/-- Full-kernel wrapper for the varying-prefix budget bridge.  The generator
hypothesis is explicit and indexed by canonical prefixes, so no automatic
product-generation or projective-limit construction is inferred. -/
theorem isApproxDP_of_measurable_cylinder_prefix_budget_tendsto
    (T : InfiniteTranscript (X := X) (n := n) Z)
    {R : Dataset X n → Dataset X n → Prop}
    {εlim δlim : ℝ} (ε δ : ℕ → ℝ)
    (hmarginal : ∀ k, IsApproxDPKernel (T.marginal (Finset.range k)) R
      (ε k) (δ k))
    (hε : Tendsto ε atTop (𝓝 εlim))
    (hδ : Tendsto δ atTop (𝓝 δlim))
    (hgen : ∀ A : Set (Π j, Z j), MeasurableSet A →
      ∃ C : ℕ → Set (Π j, Z j),
        (∀ k, ∃ B : Set (Π i : Finset.range k, Z i),
          MeasurableSet B ∧ C k = (Finset.range k).restrict ⁻¹' B) ∧
        Monotone C ∧ ⋃ k, C k = A) :
    IsApproxDPKernel T.kernel R εlim δlim := by
  intro S U hSU A hA
  obtain ⟨C, hC, hmono, hUnion⟩ := hgen A hA
  exact isApproxDP_on_measurable_of_monotone_cylinder_prefix_budget_tendsto
    T ε δ hmarginal hε hδ hSU hA C hC hmono hUnion

/-- Consume an externally supplied projective-limit kernel directly.  The
finite marginal maps, their varying prefix budgets, and the canonical-prefix
event generator are all explicit inputs; this is only a packaging theorem
for an already existing full kernel and does not provide projective-limit
existence. -/
theorem isApproxDP_of_supplied_projective_limit_of_prefix_budget_tendsto
    (K : Kernel (Dataset X n) (Π j, Z j))
    (hK : IsMarkovKernel K)
    (marginal : (s : Finset ℕ) → Kernel (Dataset X n) (Π i : s, Z i))
    (hmarginal_map : ∀ s, K.map s.restrict = marginal s)
    {R : Dataset X n → Dataset X n → Prop}
    {εlim δlim : ℝ} (ε δ : ℕ → ℝ)
    (hmarginal : ∀ k, IsApproxDPKernel (marginal (Finset.range k)) R
      (ε k) (δ k))
    (hε : Tendsto ε atTop (𝓝 εlim))
    (hδ : Tendsto δ atTop (𝓝 δlim))
    (hgen : ∀ A : Set (Π j, Z j), MeasurableSet A →
      ∃ C : ℕ → Set (Π j, Z j),
        (∀ k, ∃ B : Set (Π i : Finset.range k, Z i),
          MeasurableSet B ∧ C k = (Finset.range k).restrict ⁻¹' B) ∧
        Monotone C ∧ ⋃ k, C k = A) :
    IsApproxDPKernel K R εlim δlim := by
  exact isApproxDP_of_measurable_cylinder_prefix_budget_tendsto
    (ofSuppliedProjectiveLimit K hK marginal hmarginal_map)
    ε δ hmarginal hε hδ hgen

/- A finite coordinate set is contained in a canonical prefix.  This lets
   adaptive-prefix certificates, which naturally control only `range k`, be
   consumed by arbitrary finite-cylinder events. -/
theorem marginal_isApproxDP_of_prefix_budgets
    (T : InfiniteTranscript (X := X) (n := n) Z)
    {R : Dataset X n → Dataset X n → Prop}
    {εlim δlim : ℝ} (ε δ : ℕ → ℝ)
    (hmarginal : ∀ k, IsApproxDPKernel (T.marginal (Finset.range k)) R
      (ε k) (δ k))
    (hε : ∀ k, ε k ≤ εlim) (hδ : ∀ k, δ k ≤ δlim) :
    ∀ s, IsApproxDPKernel (T.marginal s) R εlim δlim := by
  intro s
  let k : ℕ := s.sup id + 1
  have hsk : s ⊆ Finset.range k := by
    intro i hi
    apply Finset.mem_range.mpr
    exact Nat.lt_succ_of_le (Finset.le_sup (s := s) (f := id) hi)
  have hpost : IsApproxDPKernel
      ((T.marginal (Finset.range k)).map (Finset.restrict₂ hsk))
      R (ε k) (δ k) :=
    IsApproxDPKernel.postprocess _ _ (Finset.measurable_restrict₂ hsk)
      (hmarginal k)
  have hpost' : IsApproxDPKernel
      ((T.marginal (Finset.range k)).map (Finset.restrict₂ hsk))
      R εlim δlim :=
    IsApproxDPKernel.mono hpost (fun _ _ h => h) (hε k) (hδ k)
  rw [T.marginal_map_restrict₂ hsk] at hpost'
  exact hpost'

/-- Every fixed finite marginal inherits the limit of the canonical-prefix
budgets.  Its coordinates lie in all sufficiently long prefixes, so the same
marginal event can be held fixed while the privacy parameters converge.
Neither monotonicity of the budgets nor an eventwise cylinder approximation
is needed.  The full transcript kernel remains an explicit input. -/
theorem marginal_isApproxDP_of_prefix_budget_tendsto
    (T : InfiniteTranscript (X := X) (n := n) Z)
    {R : Dataset X n → Dataset X n → Prop}
    {εlim δlim : ℝ} (ε δ : ℕ → ℝ)
    (hmarginal : ∀ k, IsApproxDPKernel (T.marginal (Finset.range k)) R
      (ε k) (δ k))
    (hε : Tendsto ε atTop (𝓝 εlim))
    (hδ : Tendsto δ atTop (𝓝 δlim))
    (s : Finset ℕ) :
    IsApproxDPKernel (T.marginal s) R εlim δlim := by
  intro S U hSU A hA
  have hfactor : Tendsto (fun k => approxDPFactor (ε k)) atTop
      (𝓝 (approxDPFactor εlim)) :=
    (ENNReal.continuous_ofReal.tendsto _).comp
      ((Real.continuous_exp.tendsto _).comp hε)
  have hdefect : Tendsto (fun k => approxDPDefect (δ k)) atTop
      (𝓝 (approxDPDefect δlim)) :=
    (ENNReal.continuous_ofReal.tendsto _).comp hδ
  have hfactor_ne : approxDPFactor εlim ≠ 0 := by
    exact (ENNReal.ofReal_pos.mpr (Real.exp_pos εlim)).ne'
  apply ge_of_tendsto ((ENNReal.Tendsto.mul_const hfactor (Or.inl hfactor_ne)).add hdefect)
  filter_upwards [eventually_ge_atTop (s.sup id + 1)] with k hk
  have hsk : s ⊆ Finset.range k := by
    intro i hi
    exact Finset.mem_range.mpr
      ((Nat.lt_succ_of_le (Finset.le_sup (s := s) (f := id) hi)).trans_le hk)
  have hpost := IsApproxDPKernel.postprocess _ _
    (Finset.measurable_restrict₂ hsk) (hmarginal k)
  rw [T.marginal_map_restrict₂ hsk] at hpost
  exact hpost S U hSU A hA

/-- Convergent privacy budgets for all canonical prefixes imply the same
limiting budget on the full product σ-algebra.  The supplied Markov law makes
the cylinder algebra measure-dense, so an additional monotone-cylinder
representation of every measurable event is unnecessary.  This theorem does
not construct a law from an arbitrary projective family. -/
theorem isApproxDP_of_prefix_budget_tendsto
    (T : InfiniteTranscript (X := X) (n := n) Z)
    {R : Dataset X n → Dataset X n → Prop}
    {εlim δlim : ℝ} (ε δ : ℕ → ℝ)
    (hmarginal : ∀ k, IsApproxDPKernel (T.marginal (Finset.range k)) R
      (ε k) (δ k))
    (hε : Tendsto ε atTop (𝓝 εlim))
    (hδ : Tendsto δ atTop (𝓝 δlim)) :
    IsApproxDPKernel T.kernel R εlim δlim := by
  exact isApproxDP_of_cylinder T
    (marginal_isApproxDP_of_prefix_budget_tendsto T ε δ hmarginal hε hδ)

/- The prefix-budget bridge is the event-level interface consumed by the
   cylinder theorem above.  The enclosing prefix may depend on the finite
   coordinate set; the resulting budget is enlarged to one common limit. -/
theorem isApproxDP_on_cylinder_of_prefix_budgets
    (T : InfiniteTranscript (X := X) (n := n) Z)
    {R : Dataset X n → Dataset X n → Prop}
    {εlim δlim : ℝ} (ε δ : ℕ → ℝ)
    (hmarginal : ∀ k, IsApproxDPKernel (T.marginal (Finset.range k)) R
      (ε k) (δ k))
    (hε : ∀ k, ε k ≤ εlim) (hδ : ∀ k, δ k ≤ δlim)
    {S U : Dataset X n} (hSU : R S U)
    {A : Set (Π j, Z j)} (hA : A ∈ measurableCylinders Z) :
    T.kernel S A ≤ approxDPFactor εlim * T.kernel U A + approxDPDefect δlim := by
  exact isApproxDP_on_cylinder T
    (marginal_isApproxDP_of_prefix_budgets T ε δ hmarginal hε hδ) hSU hA

/- The preceding theorem enlarges every prefix budget to one common envelope.
   For a finite-cylinder event this enlargement is unnecessary: the event
   depends on a single finite prefix, whose own budget is the exact one that
   should be exposed to downstream finite-prefix arguments. -/
theorem isApproxDP_on_cylinder_of_prefix_budget
    (T : InfiniteTranscript (X := X) (n := n) Z)
    {R : Dataset X n → Dataset X n → Prop}
    (ε δ : ℕ → ℝ)
    (hmarginal : ∀ k, IsApproxDPKernel (T.marginal (Finset.range k)) R
      (ε k) (δ k))
    {S U : Dataset X n} (hSU : R S U)
    {A : Set (Π j, Z j)} (hA : A ∈ measurableCylinders Z) :
    ∃ k : ℕ,
      T.kernel S A ≤ approxDPFactor (ε k) * T.kernel U A +
        approxDPDefect (δ k) := by
  obtain ⟨s, B, hB, rfl⟩ := (mem_measurableCylinders A).1 hA
  let k : ℕ := s.sup id + 1
  have hsk : s ⊆ Finset.range k := by
    intro i hi
    apply Finset.mem_range.mpr
    exact Nat.lt_succ_of_le (Finset.le_sup (s := s) (f := id) hi)
  have hpost : IsApproxDPKernel
      ((T.marginal (Finset.range k)).map (Finset.restrict₂ hsk))
      R (ε k) (δ k) :=
    IsApproxDPKernel.postprocess _ _ (Finset.measurable_restrict₂ hsk)
      (hmarginal k)
  rw [T.marginal_map_restrict₂ hsk] at hpost
  refine ⟨k, ?_⟩
  change T.kernel S (s.restrict ⁻¹' B) ≤
    approxDPFactor (ε k) * T.kernel U (s.restrict ⁻¹' B) +
      approxDPDefect (δ k)
  rw [← Measure.map_apply (Finset.measurable_restrict s) hB,
    ← Measure.map_apply (Finset.measurable_restrict s) hB,
    ← Kernel.map_apply T.kernel (Finset.measurable_restrict s) S,
    ← Kernel.map_apply T.kernel (Finset.measurable_restrict s) U]
  rw [← T.marginal_map s] at hpost
  exact hpost S U hSU B hB

/- The same bridge packages the supplied monotone-cylinder hypothesis into a
   full kernel statement.  The generator/approximation hypothesis remains
   explicit, so this theorem does not infer a product σ-algebra result. -/
theorem isApproxDP_of_measurable_cylinder_approximation_of_prefix_budgets
    (T : InfiniteTranscript (X := X) (n := n) Z)
    {R : Dataset X n → Dataset X n → Prop}
    {εlim δlim : ℝ} (ε δ : ℕ → ℝ)
    (hmarginal : ∀ k, IsApproxDPKernel (T.marginal (Finset.range k)) R
      (ε k) (δ k))
    (hε : ∀ k, ε k ≤ εlim) (hδ : ∀ k, δ k ≤ δlim)
    (hgen : ∀ A : Set (Π j, Z j), MeasurableSet A →
      ∃ C : ℕ → Set (Π j, Z j),
        (∀ k, C k ∈ measurableCylinders Z) ∧ Monotone C ∧
          ⋃ k, C k = A) :
    IsApproxDPKernel T.kernel R εlim δlim := by
  exact isApproxDP_of_measurable_cylinder_approximation T
    (marginal_isApproxDP_of_prefix_budgets T ε δ hmarginal hε hδ) hgen

end InfiniteTranscript

/-! ### Infinite budget and finite-prefix summands -/

/-- The contribution of stage `j` to the defect after `n` stages. -/
noncomputable def approxDPBudgetInfiniteTerm
    (ε δ : ℕ → ℝ) (n j : ℕ) : ℝ :=
  if j < n then
    δ j * Real.exp (∑ i ∈ Finset.range n, if j < i then ε i else 0)
  else 0

/-- The numerical infinite affine budget.  Its second coordinate is only
meaningful under the summability hypotheses used below; defining it by the
usual totalized `tsum` keeps the interface non-partial while the theorems
state the exact assumptions under which it represents the intended series. -/
noncomputable def approxDPBudgetInfinite (ε δ : ℕ → ℝ) : ℝ × ℝ :=
  (∑' i, ε i,
    ∑' j, δ j * Real.exp (∑' i, if j < i then ε i else 0))

/-! The pure endpoint is useful as an explicit normalization of the affine
budget object.  It lets callers move between the recursive finite budget and
the usual pure-DP sum without unfolding the recursion at each use. -/

theorem approxDPBudgetFin_pure (k : ℕ) (ε : Fin k → ℝ) :
    approxDPBudgetFin k ε (fun _ => 0) = (∑ j, ε j, 0) := by
  apply Prod.ext
  · exact approxDPBudgetFin_fst k ε (fun _ => 0)
  · rw [approxDPBudgetFin_snd]
    simp

theorem approxDPBudgetInfinite_pure (ε : ℕ → ℝ) :
    approxDPBudgetInfinite ε (fun _ => 0) = (∑' i, ε i, 0) := by
  simp [approxDPBudgetInfinite]

/-- The finite defect closed form can be written as a natural-number series. -/
theorem approxDPBudgetFin_prefix_snd
    (ε δ : ℕ → ℝ) (n : ℕ) :
    (approxDPBudgetFin n (fun j : Fin n => ε j)
      (fun j : Fin n => δ j)).2 =
      ∑' j, approxDPBudgetInfiniteTerm ε δ n j := by
  rw [approxDPBudgetFin_snd]
  have hin (j : Fin n) :
      (∑ i : Fin n, if j < i then ε i else 0) =
        ∑ i ∈ Finset.range n, if (j : ℕ) < i then ε i else 0 := by
    change (∑ i : Fin n, if (j : ℕ) < (i : ℕ) then ε i else 0) = _
    simpa only using
      (Fin.sum_univ_eq_sum_range (fun i => if (j : ℕ) < i then ε i else 0) n)
  simp_rw [hin]
  have hout :
      (∑ j : Fin n, δ j * Real.exp
        (∑ i ∈ Finset.range n, if (j : ℕ) < i then ε i else 0)) =
        ∑ j ∈ Finset.range n, approxDPBudgetInfiniteTerm ε δ n j := by
    let f : ℕ → ℝ := fun j => δ j * Real.exp
      (∑ i ∈ Finset.range n, if j < i then ε i else 0)
    change (∑ j : Fin n, f (j : ℕ)) = _
    rw [Fin.sum_univ_eq_sum_range f n]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j < n := Finset.mem_range.mp hj
    simp [approxDPBudgetInfiniteTerm, f, hj']
  rw [hout]
  rw [tsum_eq_sum (s := Finset.range n)]
  intro j hj
  have hj' : ¬ j < n := by simpa only [Finset.mem_range] using hj
  simp [approxDPBudgetInfiniteTerm, hj']

/-! ### Summability and pointwise limits -/

theorem summable_approxDPBudgetInfiniteTail (ε : ℕ → ℝ) (j : ℕ)
    (hε : Summable ε) :
    Summable (fun i => if j < i then ε i else 0) := by
  apply hε.indicator {i : ℕ | j < i} |>.congr
  intro i
  simp [Set.indicator]

theorem approxDPBudgetInfiniteTerm_tendsto
    (ε δ : ℕ → ℝ) (j : ℕ) (hε : Summable ε) :
    Tendsto (fun n => approxDPBudgetInfiniteTerm ε δ n j) atTop
      (𝓝 (δ j * Real.exp (∑' i, if j < i then ε i else 0))) := by
  have hpartial :
      Tendsto (fun n => ∑ i ∈ Finset.range n, if j < i then ε i else 0) atTop
        (𝓝 (∑' i, if j < i then ε i else 0)) :=
    (summable_approxDPBudgetInfiniteTail ε j hε).hasSum.tendsto_sum_nat
  have hexp :
      Tendsto (fun n => Real.exp (∑ i ∈ Finset.range n,
        if j < i then ε i else 0)) atTop
        (𝓝 (Real.exp (∑' i, if j < i then ε i else 0))) :=
    Real.continuous_exp.continuousAt.tendsto.comp hpartial
  have hmul := hexp.const_mul (δ j)
  apply hmul.congr'
  filter_upwards [eventually_gt_atTop j] with n hjn
  simp [approxDPBudgetInfiniteTerm, hjn]

theorem approxDPBudgetInfiniteTerm_nonneg
    (ε δ : ℕ → ℝ) (n j : ℕ) (hδ : ∀ i, 0 ≤ δ i) :
    0 ≤ approxDPBudgetInfiniteTerm ε δ n j := by
  by_cases hjn : j < n
  · simp only [approxDPBudgetInfiniteTerm, ite_eq_left hjn]
    exact mul_nonneg (hδ j) (Real.exp_pos _).le
  · simp [approxDPBudgetInfiniteTerm, hjn]

theorem approxDPBudgetInfiniteTerm_norm_le
    (ε δ : ℕ → ℝ) (n j : ℕ) (hε : Summable ε)
    (hε_nonneg : ∀ i, 0 ≤ ε i) (hδ : ∀ i, 0 ≤ δ i) :
    ‖approxDPBudgetInfiniteTerm ε δ n j‖ ≤
      δ j * Real.exp (∑' i, if j < i then ε i else 0) := by
  by_cases hjn : j < n
  · have hpartial :
        (∑ i ∈ Finset.range n, if j < i then ε i else 0) ≤
          ∑' i, if j < i then ε i else 0 := by
      apply (summable_approxDPBudgetInfiniteTail ε j hε).sum_le_tsum
      intro i hi
      split_ifs
      · exact hε_nonneg i
      · positivity
    have hexp : Real.exp (∑ i ∈ Finset.range n,
        if j < i then ε i else 0) ≤
        Real.exp (∑' i, if j < i then ε i else 0) :=
      Real.exp_le_exp.mpr hpartial
    have hterm : 0 ≤ approxDPBudgetInfiniteTerm ε δ n j :=
      approxDPBudgetInfiniteTerm_nonneg ε δ n j hδ
    rw [Real.norm_eq_abs, abs_of_nonneg hterm]
    simp only [approxDPBudgetInfiniteTerm, ite_eq_left hjn]
    exact mul_le_mul_of_nonneg_left hexp (hδ j)
  · simp only [approxDPBudgetInfiniteTerm, ite_eq_right hjn, norm_zero]
    exact mul_nonneg (hδ j) (Real.exp_pos _).le

/-! ### Closed-form convergence of the finite budget -/

theorem approxDPBudgetInfinite_fst_prefix_tendsto
    (ε δ : ℕ → ℝ) (hε : Summable ε) :
    Tendsto (fun n => (approxDPBudgetFin n (fun j : Fin n => ε j)
      (fun j : Fin n => δ j)).1) atTop
      (𝓝 ((approxDPBudgetInfinite ε δ).1)) := by
  rw [approxDPBudgetInfinite]
  rw [show
      (fun n => (approxDPBudgetFin n (fun j : Fin n => ε j)
        (fun j : Fin n => δ j)).1) =
        (fun n => ∑ i ∈ Finset.range n, ε i) by
    funext n
    rw [approxDPBudgetFin_fst]
    exact (Finset.sum_range ε).symm]
  exact hε.hasSum.tendsto_sum_nat

theorem approxDPBudgetInfinite_snd_prefix_tendsto
    (ε δ : ℕ → ℝ) (hε : Summable ε)
    (hε_nonneg : ∀ i, 0 ≤ ε i) (hδ : ∀ i, 0 ≤ δ i)
    (hweighted : Summable (fun j => δ j * Real.exp
      (∑' i, if j < i then ε i else 0))) :
    Tendsto (fun n => (approxDPBudgetFin n (fun j : Fin n => ε j)
      (fun j : Fin n => δ j)).2) atTop
      (𝓝 ((approxDPBudgetInfinite ε δ).2)) := by
  have ht := tendsto_tsum_of_dominated_convergence hweighted
    (fun j => approxDPBudgetInfiniteTerm_tendsto ε δ j hε)
    (Filter.Eventually.of_forall (fun n j =>
      approxDPBudgetInfiniteTerm_norm_le ε δ n j hε hε_nonneg hδ))
  rw [approxDPBudgetInfinite]
  rw [show
      (fun n => (approxDPBudgetFin n (fun j : Fin n => ε j)
        (fun j : Fin n => δ j)).2) =
        (fun n => ∑' j, approxDPBudgetInfiniteTerm ε δ n j) by
    funext n
    exact (approxDPBudgetFin_prefix_snd ε δ n)]
  exact ht

/-! ### Monotonicity and finite upper bounds -/

theorem approxDPBudgetInfinite_fst_prefix_le
    (ε δ : ℕ → ℝ) (n : ℕ) (hε : Summable ε)
    (hε_nonneg : ∀ i, 0 ≤ ε i) :
    (approxDPBudgetFin n (fun j : Fin n => ε j)
      (fun j : Fin n => δ j)).1 ≤ (approxDPBudgetInfinite ε δ).1 := by
  rw [approxDPBudgetFin_fst, approxDPBudgetInfinite]
  rw [← Finset.sum_range]
  apply hε.sum_le_tsum
  intro i hi
  exact hε_nonneg i

theorem approxDPBudgetInfinite_snd_prefix_le
    (ε δ : ℕ → ℝ) (n : ℕ) (hε : Summable ε)
    (hε_nonneg : ∀ i, 0 ≤ ε i) (hδ : ∀ i, 0 ≤ δ i)
    (hweighted : Summable (fun j => δ j * Real.exp
      (∑' i, if j < i then ε i else 0))) :
    (approxDPBudgetFin n (fun j : Fin n => ε j)
      (fun j : Fin n => δ j)).2 ≤ (approxDPBudgetInfinite ε δ).2 := by
  rw [approxDPBudgetFin_prefix_snd, approxDPBudgetInfinite]
  calc
    (∑' j, approxDPBudgetInfiniteTerm ε δ n j) =
        ∑ j ∈ Finset.range n, approxDPBudgetInfiniteTerm ε δ n j := by
      rw [tsum_eq_sum (s := Finset.range n)]
      intro j hj
      have hj' : ¬ j < n := by simpa only [Finset.mem_range] using hj
      simp [approxDPBudgetInfiniteTerm, hj']
    _ ≤ ∑ j ∈ Finset.range n, δ j * Real.exp
        (∑' i, if j < i then ε i else 0) := by
      apply Finset.sum_le_sum
      intro j hj
      have hterm : 0 ≤ approxDPBudgetInfiniteTerm ε δ n j :=
        approxDPBudgetInfiniteTerm_nonneg ε δ n j hδ
      simpa only [Real.norm_eq_abs, abs_of_nonneg hterm] using
        approxDPBudgetInfiniteTerm_norm_le ε δ n j hε hε_nonneg hδ
    _ ≤ ∑' j, δ j * Real.exp
        (∑' i, if j < i then ε i else 0) := by
      apply hweighted.sum_le_tsum
      intro j hj
      exact mul_nonneg (hδ j) (Real.exp_pos _).le

theorem approxDPBudgetInfinite_fst_prefix_mono
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) :
    Monotone (fun n => (approxDPBudgetFin n (fun j : Fin n => ε j)
      (fun j : Fin n => δ j)).1) := by
  apply monotone_nat_of_le_succ
  intro n
  have hstep :
      (approxDPBudgetFin (n + 1) (fun j : Fin (n + 1) => ε j)
        (fun j : Fin (n + 1) => δ j)).1 =
        (approxDPBudgetFin n (fun j : Fin n => ε j)
          (fun j : Fin n => δ j)).1 + ε n := by
    rw [approxDPBudgetFin]
    rfl
  rw [hstep]
  exact le_add_of_nonneg_right (hε n)

theorem approxDPBudgetInfinite_snd_prefix_mono
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n) :
    Monotone (fun n => (approxDPBudgetFin n (fun j : Fin n => ε j)
      (fun j : Fin n => δ j)).2) := by
  apply monotone_nat_of_le_succ
  intro n
  have hstep :
      (approxDPBudgetFin (n + 1) (fun j : Fin (n + 1) => ε j)
        (fun j : Fin (n + 1) => δ j)).2 =
        Real.exp (ε n) * (approxDPBudgetFin n (fun j : Fin n => ε j)
          (fun j : Fin n => δ j)).2 + δ n := by
    rw [approxDPBudgetFin]
    rfl
  rw [hstep]
  have hD : 0 ≤ (approxDPBudgetFin n (fun j : Fin n => ε j)
      (fun j : Fin n => δ j)).2 :=
    approxDPBudgetFin_nonneg_delta n _ _ (fun j => hδ j)
  have hE : 1 ≤ Real.exp (ε n) := by
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (hε n)
  calc
    _ ≤ Real.exp (ε n) * (approxDPBudgetFin n (fun j : Fin n => ε j)
      (fun j : Fin n => δ j)).2 := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hE hD
    _ ≤ _ := le_add_of_nonneg_right (hδ n)

/-! ### A simple sufficient condition for the weighted summability hypothesis -/

theorem summable_approxDPBudgetInfinite_weighted_of_summable
    (ε δ : ℕ → ℝ) (hε : Summable ε) (hδ : Summable δ)
    (hε_nonneg : ∀ i, 0 ≤ ε i) (hδ_nonneg : ∀ i, 0 ≤ δ i) :
    Summable (fun j => δ j * Real.exp
      (∑' i, if j < i then ε i else 0)) := by
  apply (hδ.mul_left (Real.exp (∑' i, ε i))).of_norm_bounded
  intro j
  have htail_le : (∑' i, if j < i then ε i else 0) ≤ ∑' i, ε i := by
    apply Summable.tsum_le_tsum
    · intro i
      split_ifs
      · exact le_rfl
      · exact hε_nonneg i
    · exact summable_approxDPBudgetInfiniteTail ε j hε
    · exact hε
  have hj : 0 ≤ δ j * Real.exp (∑' i, if j < i then ε i else 0) :=
    mul_nonneg (hδ_nonneg j) (Real.exp_pos _).le
  rw [Real.norm_eq_abs, abs_of_nonneg hj]
  calc
    δ j * Real.exp (∑' i, if j < i then ε i else 0) ≤
        δ j * Real.exp (∑' i, ε i) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr htail_le) (hδ_nonneg j)
    _ = Real.exp (∑' i, ε i) * δ j := by ring

/-! ### Monotonicity of the infinite budget -/

/-
The infinite affine budget is monotone under coordinatewise enlargement of
the stage budgets.  The summability hypotheses are explicit because the
definition uses real `tsum`s, and they also provide the domination needed for
the weighted defect series.  This is the numerical interface used when a
finite or adaptive composition certificate is relaxed to a common infinite
budget envelope.
-/
theorem approxDPBudgetInfinite_mono
    (ε δ ε' δ' : ℕ → ℝ)
    (hε : Summable ε) (hε' : Summable ε')
    (hδ : Summable δ) (hδ' : Summable δ')
    (hε_nonneg : ∀ i, 0 ≤ ε i) (hε'_nonneg : ∀ i, 0 ≤ ε' i)
    (hδ_nonneg : ∀ j, 0 ≤ δ j) (hδ'_nonneg : ∀ j, 0 ≤ δ' j)
    (hε_le : ∀ i, ε i ≤ ε' i) (hδ_le : ∀ j, δ j ≤ δ' j) :
    approxDPBudgetInfinite ε δ ≤ approxDPBudgetInfinite ε' δ' := by
  rw [approxDPBudgetInfinite, approxDPBudgetInfinite]
  constructor
  · change (∑' i, ε i) ≤ ∑' i, ε' i
    exact Summable.tsum_le_tsum (fun i => hε_le i) hε hε'
  · have hweighted : Summable (fun j => δ j * Real.exp
        (∑' i, if j < i then ε i else 0)) :=
      summable_approxDPBudgetInfinite_weighted_of_summable ε δ hε hδ
        hε_nonneg hδ_nonneg
    have hweighted' : Summable (fun j => δ' j * Real.exp
        (∑' i, if j < i then ε' i else 0)) :=
      summable_approxDPBudgetInfinite_weighted_of_summable ε' δ' hε' hδ'
        hε'_nonneg hδ'_nonneg
    change (∑' j, δ j * Real.exp
        (∑' i, if j < i then ε i else 0)) ≤
      ∑' j, δ' j * Real.exp
        (∑' i, if j < i then ε' i else 0)
    apply Summable.tsum_le_tsum _ hweighted hweighted'
    intro j
    have htail : (∑' i, if j < i then ε i else 0) ≤
        ∑' i, if j < i then ε' i else 0 := by
      apply Summable.tsum_le_tsum (f := fun i => if j < i then ε i else 0)
        (g := fun i => if j < i then ε' i else 0)
      · intro i
        split_ifs with hji
        · exact hε_le i
        · exact le_rfl
      · exact summable_approxDPBudgetInfiniteTail ε j hε
      · exact summable_approxDPBudgetInfiniteTail ε' j hε'
    have hexp : Real.exp (∑' i, if j < i then ε i else 0) ≤
        Real.exp (∑' i, if j < i then ε' i else 0) :=
      Real.exp_le_exp.mpr htail
    calc
      δ j * Real.exp (∑' i, if j < i then ε i else 0) ≤
          δ' j * Real.exp (∑' i, if j < i then ε i else 0) :=
        mul_le_mul_of_nonneg_right (hδ_le j) (Real.exp_pos _).le
      _ ≤ δ' j * Real.exp (∑' i, if j < i then ε' i else 0) :=
        mul_le_mul_of_nonneg_left hexp (hδ'_nonneg j)

/-- When the stage privacy and defect budgets are summable and nonnegative,
the complete finite affine budget converges to the numerical infinite budget.
This is only a statement about the two real budget coordinates; it does not
construct an infinite transcript kernel. -/
theorem approxDPBudgetInfinite_prefix_tendsto_of_summable
    (ε δ : ℕ → ℝ) (hε : Summable ε) (hδ : Summable δ)
    (hε_nonneg : ∀ i, 0 ≤ ε i) (hδ_nonneg : ∀ i, 0 ≤ δ i) :
    Tendsto (fun n => approxDPBudgetFin n (fun j : Fin n => ε j)
      (fun j : Fin n => δ j)) atTop
      (𝓝 (approxDPBudgetInfinite ε δ)) := by
  have hsnd : Tendsto (fun n => (approxDPBudgetFin n (fun j : Fin n => ε j)
      (fun j : Fin n => δ j)).2) atTop
      (𝓝 ((approxDPBudgetInfinite ε δ).2)) :=
    approxDPBudgetInfinite_snd_prefix_tendsto ε δ hε hε_nonneg hδ_nonneg
      (summable_approxDPBudgetInfinite_weighted_of_summable ε δ hε hδ
        hε_nonneg hδ_nonneg)
  convert (approxDPBudgetInfinite_fst_prefix_tendsto ε δ hε).prodMk_nhds hsnd using 1

/- The numerical infinite budget is the least coordinatewise upper bound of
   all finite prefix budgets.  This exposes the precise order-theoretic
   meaning of the finite-to-infinite relaxation used by adaptive composition.
   It is still only a statement about budget pairs, with no transcript limit. -/
theorem approxDPBudgetInfinite_isLUB_prefix
    (ε δ : ℕ → ℝ) (hε : Summable ε) (hδ : Summable δ)
    (hε_nonneg : ∀ i, 0 ≤ ε i) (hδ_nonneg : ∀ i, 0 ≤ δ i) :
    IsLUB (Set.range (fun n => approxDPBudgetFin n
      (fun j : Fin n => ε j) (fun j : Fin n => δ j)))
      (approxDPBudgetInfinite ε δ) := by
  have hweighted : Summable (fun j => δ j * Real.exp
      (∑' i, if j < i then ε i else 0)) :=
    summable_approxDPBudgetInfinite_weighted_of_summable ε δ hε hδ
      hε_nonneg hδ_nonneg
  refine ⟨?_, ?_⟩
  · intro p hp
    rcases hp with ⟨k, rfl⟩
    exact Prod.le_def.mpr ⟨
      approxDPBudgetInfinite_fst_prefix_le ε δ k hε hε_nonneg,
      approxDPBudgetInfinite_snd_prefix_le ε δ k hε hε_nonneg hδ_nonneg
        hweighted⟩
  · intro p hp
    apply Prod.le_def.mpr
    constructor
    · apply le_of_tendsto (approxDPBudgetInfinite_fst_prefix_tendsto ε δ hε)
      filter_upwards [] with k
      exact (Prod.le_def.mp (hp ⟨k, rfl⟩)).1
    · apply le_of_tendsto (approxDPBudgetInfinite_snd_prefix_tendsto ε δ hε
        hε_nonneg hδ_nonneg hweighted)
      filter_upwards [] with k
      exact (Prod.le_def.mp (hp ⟨k, rfl⟩)).2

/-- Every finite adaptive transcript is controlled by the numerical infinite
budget when its nonnegative stage budgets are summable.  The theorem applies
the finite transcript composition result and then enlarges both coordinates
to their infinite-budget upper bounds; it makes no claim about an infinite
transcript mechanism. -/
theorem runAdaptive_isApproxDP_le_infiniteBudget
    {X : Type*} [MeasurableSpace X] {n : ℕ}
    (Z : ℕ → Type*) [∀ j, MeasurableSpace (Z j)]
    (k : ℕ) (A : AdaptiveStages (X := X) (n := n) Z k)
    [hmarkov : ∀ j, IsMarkovKernel (A j)]
    (ε δ : ℕ → ℝ) (hε : Summable ε) (hδsum : Summable δ)
    (hε_nonneg : ∀ j, 0 ≤ ε j) (hδ_nonneg : ∀ j, 0 ≤ δ j)
    (hA : ∀ j, ∀ h : AdaptiveHistory Z j.val,
      IsApproxDP (mechanismAtHistory (A j) h) (ε j) (δ j)) :
    IsApproxDP (runAdaptive Z k A)
      (approxDPBudgetInfinite ε δ).1 (approxDPBudgetInfinite ε δ).2 := by
  apply isApproxDP_mono _
    (runAdaptive_isApproxDP Z k A (fun j => ε j) (fun j => δ j)
      (fun j => hδ_nonneg j) hA)
  · exact approxDPBudgetInfinite_fst_prefix_le ε δ k hε hε_nonneg
  · exact approxDPBudgetInfinite_snd_prefix_le ε δ k hε hε_nonneg hδ_nonneg
      (summable_approxDPBudgetInfinite_weighted_of_summable ε δ hε hδsum
        hε_nonneg hδ_nonneg)

/-- The pure-DP endpoint of the numerical infinite-budget bound.  Every
stage has zero additive defect, so the finite transcript remains pure DP
with the summed privacy parameter.  This is still a statement about each
finite `runAdaptive` transcript; it does not construct an infinite
transcript kernel. -/
theorem runAdaptive_isApproxDP_le_infiniteBudget_pure
    {X : Type*} [MeasurableSpace X] {n : ℕ}
    (Z : ℕ → Type*) [∀ j, MeasurableSpace (Z j)]
    (k : ℕ) (A : AdaptiveStages (X := X) (n := n) Z k)
    [hmarkov : ∀ j, IsMarkovKernel (A j)]
    (ε : ℕ → ℝ) (hε : Summable ε)
    (hε_nonneg : ∀ j, 0 ≤ ε j)
    (hA : ∀ j, ∀ h : AdaptiveHistory Z j.val,
      IsApproxDP (mechanismAtHistory (A j) h) (ε j) 0) :
    IsApproxDP (runAdaptive Z k A) (∑' i, ε i) 0 := by
  have hδ : Summable (fun _ : ℕ => (0 : ℝ)) := summable_zero
  have hδ_nonneg : ∀ j : ℕ, 0 ≤ (0 : ℝ) := fun _ => le_rfl
  have h := runAdaptive_isApproxDP_le_infiniteBudget Z k A ε (fun _ => 0)
    hε hδ hε_nonneg hδ_nonneg (by
      intro j hhist
      simpa using hA j hhist)
  simpa [approxDPBudgetInfinite] using h

namespace InfiniteTranscript

variable {X : Type*} [MeasurableSpace X] {n : ℕ}
  {Z : ℕ → Type*} [∀ j, MeasurableSpace (Z j)]

/-- Finite affine composition certificates close to the numerical infinite
budget on every measurable transcript event.  Summability and nonnegativity
supply convergence of the two budget coordinates; existence and marginal
compatibility of the full Markov law are carried by `T`. -/
theorem isApproxDP_of_finite_prefix_budgets
    (T : InfiniteTranscript (X := X) (n := n) Z)
    {R : Dataset X n → Dataset X n → Prop} (ε δ : ℕ → ℝ)
    (hmarginal : ∀ k, IsApproxDPKernel (T.marginal (Finset.range k)) R
      (approxDPBudgetFin k (fun j : Fin k => ε j)
        (fun j : Fin k => δ j)).1
      (approxDPBudgetFin k (fun j : Fin k => ε j)
        (fun j : Fin k => δ j)).2)
    (hε : Summable ε) (hδ : Summable δ)
    (hε_nonneg : ∀ i, 0 ≤ ε i) (hδ_nonneg : ∀ i, 0 ≤ δ i) :
    IsApproxDPKernel T.kernel R
      (approxDPBudgetInfinite ε δ).1 (approxDPBudgetInfinite ε δ).2 := by
  have hlim := approxDPBudgetInfinite_prefix_tendsto_of_summable
    ε δ hε hδ hε_nonneg hδ_nonneg
  exact isApproxDP_of_prefix_budget_tendsto T
    (fun k => (approxDPBudgetFin k (fun j : Fin k => ε j)
      (fun j : Fin k => δ j)).1)
    (fun k => (approxDPBudgetFin k (fun j : Fin k => ε j)
      (fun j : Fin k => δ j)).2)
    hmarginal (continuous_fst.tendsto _ |>.comp hlim)
      (continuous_snd.tendsto _ |>.comp hlim)

/- This specialization is the direct consumer for finite adaptive composition:
   the prefix hypothesis can be discharged by `runAdaptive_isApproxDP`, while
   the two coordinatewise budget bounds are the already proved finite-to-
   infinite inequalities. -/
theorem isApproxDP_of_measurable_cylinder_approximation_of_finite_prefix_budgets
    (T : InfiniteTranscript (X := X) (n := n) Z)
    {R : Dataset X n → Dataset X n → Prop} (ε δ : ℕ → ℝ)
    (hmarginal : ∀ k, IsApproxDPKernel (T.marginal (Finset.range k)) R
      (approxDPBudgetFin k (fun j : Fin k => ε j)
        (fun j : Fin k => δ j)).1
      (approxDPBudgetFin k (fun j : Fin k => ε j)
        (fun j : Fin k => δ j)).2)
    (hε : Summable ε) (hδ : Summable δ)
    (hε_nonneg : ∀ i, 0 ≤ ε i) (hδ_nonneg : ∀ i, 0 ≤ δ i)
    (hgen : ∀ A : Set (Π j, Z j), MeasurableSet A →
      ∃ C : ℕ → Set (Π j, Z j),
        (∀ k, C k ∈ measurableCylinders Z) ∧ Monotone C ∧
          ⋃ k, C k = A) :
    IsApproxDPKernel T.kernel R
      (approxDPBudgetInfinite ε δ).1 (approxDPBudgetInfinite ε δ).2 := by
  have hmarginal' : ∀ k, IsApproxDPKernel (T.marginal (Finset.range k)) R
      ((fun k => (approxDPBudgetFin k (fun j : Fin k => ε j)
        (fun j : Fin k => δ j)).1) k)
      ((fun k => (approxDPBudgetFin k (fun j : Fin k => ε j)
        (fun j : Fin k => δ j)).2) k) := by
    intro k
    exact hmarginal k
  apply isApproxDP_of_measurable_cylinder_approximation_of_prefix_budgets T
    (ε := fun k => (approxDPBudgetFin k (fun j : Fin k => ε j)
      (fun j : Fin k => δ j)).1)
    (δ := fun k => (approxDPBudgetFin k (fun j : Fin k => ε j)
      (fun j : Fin k => δ j)).2)
    (εlim := (approxDPBudgetInfinite ε δ).1)
    (δlim := (approxDPBudgetInfinite ε δ).2)
    hmarginal'
  · intro k
    exact approxDPBudgetInfinite_fst_prefix_le ε δ k hε hε_nonneg
  · intro k
    exact approxDPBudgetInfinite_snd_prefix_le ε δ k hε hε_nonneg hδ_nonneg
      (summable_approxDPBudgetInfinite_weighted_of_summable ε δ hε hδ
        hε_nonneg hδ_nonneg)
  · exact hgen

end InfiniteTranscript

end FormalDP
