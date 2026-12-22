import FormalDP.Privacy.ApproximateDPInfinite
import FormalDP.Probability.ProjectiveKernel
import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-!
# Infinite transcript construction for approximate DP

This file supplies the conditional-kernel construction for an adaptive
infinite transcript.  A dataset is carried as a deterministic component of
every state, so each stage may depend on the dataset and on the complete
finite history.  The Ionescu--Tulcea trajectory kernel then gives a genuine
Markov kernel on the full dependent product, and its finite-prefix maps are
exposed explicitly for the projective interfaces in `ApproximateDPInfinite`.

The conditional construction works on arbitrary measurable coordinate spaces.
The separate `InfiniteTranscript.ofProjectiveFamily` constructor extends any
compatible family of finite-coordinate probability kernels on standard Borel
coordinates, using `Probability.ProjectiveKernel`. Input measurability, all
marginals and limiting privacy budgets are retained without a supplied full law.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace FormalDP

variable {D : Type*} [MeasurableSpace D]
  {Z : ℕ → Type*} [∀ j, MeasurableSpace (Z j)]

structure ConditionalTranscript where
  /-- Initial release, before any history is available. -/
  initial : Kernel D (Z 0)
  /-- Release at stage `j`, conditional on the dataset and all outputs up to `j`.
  The kernel field includes the required joint measurability in this input. -/
  stage : (j : ℕ) → Kernel (D × (Π i : Finset.Iic j, Z i)) (Z (j + 1))
  /-- The initial conditional law is a probability kernel. -/
  initial_markov : IsMarkovKernel initial
  /-- Every conditional stage law is a probability kernel. -/
  stage_markov : ∀ j, IsMarkovKernel (stage j)

namespace ConditionalTranscript

abbrev carriedState (j : ℕ) := D × Z j

def zeroIndex (j : ℕ) : Finset.Iic j := ⟨0, by simp⟩

def carriedPrefix (j : ℕ) :
    (Π i : Finset.Iic j, carriedState (D := D) (Z := Z) i) →
      D × (Π i : Finset.Iic j, Z i) := fun x =>
  ((x (zeroIndex j)).1, fun i => (x i).2)

/-- The joint measurability of a conditional stage, exposed in the form used
by integration and DP event inequalities. -/
lemma measurable_stage_apply (T : ConditionalTranscript (D := D) (Z := Z))
    (j : ℕ) {A : Set (Z (j + 1))} (hA : MeasurableSet A) :
    Measurable (fun h : D × (Π i : Finset.Iic j, Z i) => T.stage j h A) :=
  (T.stage j).measurable_coe hA

lemma measurable_carriedPrefix (j : ℕ) :
    Measurable (carriedPrefix (D := D) (Z := Z) j) := by
  have hfirst : Measurable (fun x : (Π i : Finset.Iic j, carriedState (D := D) (Z := Z) i) ↦
      (x (zeroIndex j)).1) := measurable_fst.comp (measurable_pi_apply (zeroIndex j))
  have hsecond : Measurable (fun x : (Π i : Finset.Iic j, carriedState (D := D) (Z := Z) i) ↦
      fun i ↦ (x i).2) :=
    measurable_pi_lambda _ (fun i ↦ measurable_snd.comp (measurable_pi_apply i))
  exact Measurable.prod (f := carriedPrefix (D := D) (Z := Z) j) hfirst hsecond

def carriedStage (T : ConditionalTranscript (D := D) (Z := Z)) (j : ℕ) :
    Kernel (Π i : Finset.Iic j, carriedState (D := D) (Z := Z) i)
      (carriedState (D := D) (Z := Z) (j + 1)) := by
  letI : IsMarkovKernel (T.stage j) := T.stage_markov j
  let d : Kernel (Π i : Finset.Iic j, carriedState (D := D) (Z := Z) i) D :=
    Kernel.deterministic (fun x ↦ (x (zeroIndex j)).1)
      (measurable_fst.comp (measurable_pi_apply (zeroIndex j)))
  let z : Kernel (Π i : Finset.Iic j, carriedState (D := D) (Z := Z) i) (Z (j + 1)) :=
    (T.stage j).comap (carriedPrefix (D := D) (Z := Z) j)
      (measurable_carriedPrefix (D := D) (Z := Z) j)
  exact d ×ₖ z

instance carriedStage_markov (T : ConditionalTranscript (D := D) (Z := Z)) (j : ℕ) :
    IsMarkovKernel (carriedStage T j) := by
  dsimp [carriedStage]
  letI : IsMarkovKernel (T.stage j) := T.stage_markov j
  infer_instance

def carriedFamily (T : ConditionalTranscript (D := D) (Z := Z)) :
    (j : ℕ) → Kernel (Π i : Finset.Iic j, carriedState (D := D) (Z := Z) i)
      (carriedState (D := D) (Z := Z) (j + 1)) := carriedStage T

instance carriedFamily_markov (T : ConditionalTranscript (D := D) (Z := Z)) :
    ∀ j, IsMarkovKernel (carriedFamily T j) := carriedStage_markov T

def initialCarried (T : ConditionalTranscript (D := D) (Z := Z)) :
    Kernel D (carriedState (D := D) (Z := Z) 0) := by
  letI : IsMarkovKernel T.initial := T.initial_markov
  exact Kernel.id ×ₖ T.initial

instance initialCarried_markov (T : ConditionalTranscript (D := D) (Z := Z)) :
    IsMarkovKernel (initialCarried T) := by
  dsimp [initialCarried]
  letI : IsMarkovKernel T.initial := T.initial_markov
  infer_instance

def initialPrefix (T : ConditionalTranscript (D := D) (Z := Z)) :
    Kernel D (Π i : Finset.Iic 0, carriedState (D := D) (Z := Z) i) :=
  (initialCarried T).map
    ((MeasurableEquiv.piUnique (fun i : Finset.Iic 0 ↦
      carriedState (D := D) (Z := Z) i)).symm :
      carriedState (D := D) (Z := Z) 0 → (Π i : Finset.Iic 0, carriedState (D := D) (Z := Z) i))

instance initialPrefix_markov (T : ConditionalTranscript (D := D) (Z := Z)) :
    IsMarkovKernel (initialPrefix T) := by
  dsimp [initialPrefix]
  exact Kernel.IsMarkovKernel.map _ (MeasurableEquiv.measurable _)

def carriedTrajectory (T : ConditionalTranscript (D := D) (Z := Z)) :
    Kernel D (Π j, carriedState (D := D) (Z := Z) j) :=
  (Kernel.traj (carriedFamily T) 0) ∘ₖ (initialPrefix T)

instance carriedTrajectory_markov (T : ConditionalTranscript (D := D) (Z := Z)) :
    IsMarkovKernel (carriedTrajectory T) := by
  dsimp [carriedTrajectory]
  infer_instance

/-- The finite carried prefix retains the dataset copy.  Keeping this kernel
separate from `prefixKernel` makes the conditional-stage interface available
to downstream arguments that still need the dataset. -/
def carriedPrefixKernel (T : ConditionalTranscript (D := D) (Z := Z)) (k : ℕ) :
    Kernel D (Π i : Finset.Iic k, carriedState (D := D) (Z := Z) i) :=
  (carriedTrajectory T).map (Preorder.frestrictLe k)

instance carriedPrefixKernel_markov (T : ConditionalTranscript (D := D) (Z := Z))
    (k : ℕ) : IsMarkovKernel (carriedPrefixKernel T k) := by
  dsimp [carriedPrefixKernel]
  exact Kernel.IsMarkovKernel.map _ (Preorder.measurable_frestrictLe k)

theorem carriedPrefixKernel_eq_partialTraj
    (T : ConditionalTranscript (D := D) (Z := Z)) (k : ℕ) :
    carriedPrefixKernel T k =
      Kernel.partialTraj (carriedFamily T) 0 k ∘ₖ initialPrefix T := by
  rw [carriedPrefixKernel]
  simp only [carriedTrajectory, Kernel.map_comp]
  rw [Kernel.traj_map_frestrictLe]

def dropDataset : (Π j, carriedState (D := D) (Z := Z) j) → Π j, Z j :=
  fun x j ↦ (x j).2

lemma measurable_dropDataset :
    Measurable (dropDataset (D := D) (Z := Z)) := by
  exact measurable_pi_lambda _ (fun j ↦ measurable_snd.comp (measurable_pi_apply j))
def fullKernel (T : ConditionalTranscript (D := D) (Z := Z)) : Kernel D (Π j, Z j) :=
  (carriedTrajectory T).map (dropDataset (D := D) (Z := Z))

instance fullKernel_markov (T : ConditionalTranscript (D := D) (Z := Z)) :
    IsMarkovKernel (fullKernel T) := by
  dsimp [fullKernel]
  exact Kernel.IsMarkovKernel.map _ (measurable_dropDataset (D := D) (Z := Z))

/-- The output law through the first `k + 1` coordinates of the constructed
full transcript. -/
def prefixKernel (T : ConditionalTranscript (D := D) (Z := Z)) (k : ℕ) :
    Kernel D (Π i : Finset.Iic k, Z i) :=
  (fullKernel T).map (Preorder.frestrictLe k)

instance prefixKernel_markov (T : ConditionalTranscript (D := D) (Z := Z))
    (k : ℕ) : IsMarkovKernel (prefixKernel T k) := by
  dsimp [prefixKernel]
  exact Kernel.IsMarkovKernel.map _ (Preorder.measurable_frestrictLe k)


def dropPrefix (k : ℕ) :
    (Π i : Finset.Iic k, carriedState (D := D) (Z := Z) i) → Π i : Finset.Iic k, Z i :=
  fun x i ↦ (x i).2

lemma measurable_dropPrefix (k : ℕ) : Measurable (dropPrefix (D := D) (Z := Z) k) := by
  exact measurable_pi_lambda _ (fun i ↦ measurable_snd.comp (measurable_pi_apply i))

omit [MeasurableSpace D] [(j : ℕ) → MeasurableSpace (Z j)] in
lemma dropPrefix_comp_frestrictLe (k : ℕ) :
    dropPrefix (D := D) (Z := Z) k ∘
        Preorder.frestrictLe k =
      Preorder.frestrictLe k ∘ dropDataset (D := D) (Z := Z) := by
  rfl

lemma fullKernel_prefix_map (T : ConditionalTranscript (D := D) (Z := Z)) (k : ℕ) :
    (fullKernel T).map (Preorder.frestrictLe k) =
      ((Kernel.partialTraj (carriedFamily T) 0 k) ∘ₖ (initialPrefix T)).map
        (dropPrefix (D := D) (Z := Z) k) := by
  rw [fullKernel, ← Kernel.map_comp_right _ (measurable_dropDataset (D := D) (Z := Z))
      (Preorder.measurable_frestrictLe k)]
  rw [← dropPrefix_comp_frestrictLe]
  simp only [carriedTrajectory, Kernel.map_comp]
  rw [Kernel.map_comp_right (Kernel.traj (carriedFamily T) 0)
      (Preorder.measurable_frestrictLe k) (measurable_dropPrefix k)]
  rw [Kernel.traj_map_frestrictLe]

theorem prefixKernel_eq_carriedPrefix
    (T : ConditionalTranscript (D := D) (Z := Z)) (k : ℕ) :
    prefixKernel T k =
      (carriedPrefixKernel T k).map (dropPrefix (D := D) (Z := Z) k) := by
  rw [prefixKernel, fullKernel_prefix_map]
  rw [carriedPrefixKernel_eq_partialTraj]

theorem carriedPrefixKernel_map
    (T : ConditionalTranscript (D := D) (Z := Z)) {m k : ℕ} (hmk : m ≤ k) :
    (carriedPrefixKernel T k).map
        (Preorder.frestrictLe₂ (π := fun j ↦ carriedState (D := D) (Z := Z) j) hmk) =
      carriedPrefixKernel T m := by
  rw [carriedPrefixKernel,
    ← Kernel.map_comp_right (carriedTrajectory T)
      (Preorder.measurable_frestrictLe k)
      (Preorder.measurable_frestrictLe₂ hmk),
    Preorder.frestrictLe₂_comp_frestrictLe]
  rfl

theorem prefixKernel_map
    (T : ConditionalTranscript (D := D) (Z := Z)) {m k : ℕ} (hmk : m ≤ k) :
    (prefixKernel T k).map
        (Preorder.frestrictLe₂ (π := fun j ↦ Z j) hmk) =
      prefixKernel T m := by
  rw [prefixKernel,
    ← Kernel.map_comp_right (fullKernel T)
      (Preorder.measurable_frestrictLe k)
      (Preorder.measurable_frestrictLe₂ hmk),
    Preorder.frestrictLe₂_comp_frestrictLe]
  rfl

theorem fullKernel_marginal_eq_prefix
    (T : ConditionalTranscript (D := D) (Z := Z)) (s : Finset ℕ) :
    (fullKernel T).map s.restrict =
      (prefixKernel T (s.sup id)).map
        (Finset.restrict₂ s.subset_Iic_sup_id) := by
  rw [prefixKernel,
    ← Kernel.map_comp_right (fullKernel T)
      (Preorder.measurable_frestrictLe (s.sup id))
      (Finset.measurable_restrict₂ s.subset_Iic_sup_id),
    ← Finset.restrict₂_comp_restrict s.subset_Iic_sup_id]
  rfl

/-! ### Projective-limit certificate for the constructed transcript -/

/-- The full Ionescu--Tulcea transcript is the projective limit of its
canonical finite prefixes.  The projective family is exposed through
`inducedFamily`, so this theorem is reusable by arguments stated at arbitrary
finite coordinate sets.  Its existence input is the conditional kernel family
in `ConditionalTranscript`; it does not assert that an arbitrary compatible
family of finite-prefix kernels can be extended. -/
theorem fullKernel_isProjectiveLimit
    (T : ConditionalTranscript (D := D) (Z := Z)) (S : D) :
    IsProjectiveLimit (fullKernel T S)
      (inducedFamily (fun k ↦ prefixKernel T k S)) := by
  have hproj : ∀ a b : ℕ, ∀ hab : a ≤ b,
      (prefixKernel T b S).map (Preorder.frestrictLe₂ hab) = prefixKernel T a S := by
    intro a b hab
    rw [← Kernel.map_apply (prefixKernel T b)
      (Preorder.measurable_frestrictLe₂ hab) S]
    exact congrArg (fun K : Kernel D (Π i : Finset.Iic a, Z i) ↦ K S)
      (prefixKernel_map T hab)
  have hfamily : IsProjectiveMeasureFamily
      (inducedFamily (fun k ↦ prefixKernel T k S)) :=
    isProjectiveMeasureFamily_inducedFamily _ hproj
  refine (isProjectiveLimit_nat_iff hfamily (fullKernel T S)).2 ?_
  intro k
  rw [inducedFamily_Iic]
  rw [← Kernel.map_apply (fullKernel T)
    (Preorder.measurable_frestrictLe k) S]
  rfl

noncomputable def toInfiniteKernelTranscript
    (T : ConditionalTranscript (D := D) (Z := Z)) :
    { kernel : Kernel D (Π j, Z j) // IsMarkovKernel kernel } := by
  exact ⟨fullKernel T, fullKernel_markov T⟩

noncomputable def toInfiniteTranscript
    {X : Type*} [MeasurableSpace X] {n : ℕ}
    (T : ConditionalTranscript (D := Dataset X n) (Z := Z)) :
    InfiniteTranscript (X := X) (n := n) Z where
  kernel := fullKernel T
  markov := fullKernel_markov T
  marginal := fun s ↦ (fullKernel T).map s.restrict
  marginal_map := fun _ ↦ rfl

/-- If every constructed finite prefix has the same relation-parametrized DP
bound, then every finite-coordinate marginal has that bound as well.  The
proof is the measurable postprocessing map from `Iic (s.sup id)` to `s`. -/
theorem finiteMarginal_isApproxDP_of_prefix
    {X : Type*} [MeasurableSpace X] {n : ℕ}
    (T : ConditionalTranscript (D := Dataset X n) (Z := Z))
    {R : Dataset X n → Dataset X n → Prop} {ε δ : ℝ}
    (hmarginal : ∀ k, IsApproxDPKernel (prefixKernel T k) R ε δ)
    (s : Finset ℕ) :
    IsApproxDPKernel ((fullKernel T).map s.restrict) R ε δ := by
  rw [fullKernel_marginal_eq_prefix T s]
  exact IsApproxDPKernel.postprocess _ _
    (Finset.measurable_restrict₂ s.subset_Iic_sup_id) (hmarginal (s.sup id))

/-- The conditional-kernel construction can consume finite-prefix DP
certificates and close them to the full product sigma-algebra using
measure-density of cylinders for its constructed probability law. -/
theorem fullKernel_isApproxDP_of_prefix
    {X : Type*} [MeasurableSpace X] {n : ℕ}
    (T : ConditionalTranscript (D := Dataset X n) (Z := Z))
    {R : Dataset X n → Dataset X n → Prop} {ε δ : ℝ}
    (hmarginal : ∀ k, IsApproxDPKernel (prefixKernel T k) R ε δ) :
    IsApproxDPKernel (fullKernel T) R ε δ := by
  apply InfiniteTranscript.isApproxDP_of_cylinder (toInfiniteTranscript T)
  exact fun s ↦ finiteMarginal_isApproxDP_of_prefix T hmarginal s

end ConditionalTranscript

namespace InfiniteTranscript

variable {X : Type*} [MeasurableSpace X] {n : ℕ}
  {Z : ℕ → Type*} [∀ j, MeasurableSpace (Z j)] [∀ j, StandardBorelSpace (Z j)]
  (P : (s : Finset ℕ) → Kernel (Dataset X n) (Π i : s, Z i))
  [∀ s, IsMarkovKernel (P s)]
  (hP : ∀ S, IsProjectiveMeasureFamily (fun s => P s S))

/-- Construct the full transcript from compatible finite-coordinate kernels.
No full kernel, conditional kernel or input regularity is supplied. -/
def ofProjectiveFamily : InfiniteTranscript (X := X) (n := n) Z where
  kernel := projectiveLimitKernel P hP
  markov := inferInstance
  marginal := P
  marginal_map := projectiveLimitKernel_map P hP

/-- Finite-coordinate privacy transfers to the constructed full transcript. -/
theorem ofProjectiveFamily_isApproxDP
    {R : Dataset X n → Dataset X n → Prop} {ε δ : ℝ}
    (hpriv : ∀ s, IsApproxDPKernel (P s) R ε δ) :
    IsApproxDPKernel (ofProjectiveFamily P hP).kernel R ε δ :=
  isApproxDP_of_cylinder (ofProjectiveFamily P hP) hpriv

/-- Prefix budgets need only converge; monotonicity is not assumed. -/
theorem ofProjectiveFamily_isApproxDP_of_prefix_budget_tendsto
    {R : Dataset X n → Dataset X n → Prop} {εlim δlim : ℝ}
    (ε δ : ℕ → ℝ)
    (hpriv : ∀ k, IsApproxDPKernel (P (Finset.range k)) R (ε k) (δ k))
    (hε : Tendsto ε atTop (𝓝 εlim)) (hδ : Tendsto δ atTop (𝓝 δlim)) :
    IsApproxDPKernel (ofProjectiveFamily P hP).kernel R εlim δlim :=
  isApproxDP_of_prefix_budget_tendsto (ofProjectiveFamily P hP) ε δ hpriv hε hδ

/-- The constructed kernel retains the complete summable affine privacy budget. -/
theorem ofProjectiveFamily_isApproxDP_of_finite_prefix_budgets
    {R : Dataset X n → Dataset X n → Prop} (ε δ : ℕ → ℝ)
    (hpriv : ∀ k, IsApproxDPKernel (P (Finset.range k)) R
      (approxDPBudgetFin k (fun j : Fin k => ε j) (fun j : Fin k => δ j)).1
      (approxDPBudgetFin k (fun j : Fin k => ε j) (fun j : Fin k => δ j)).2)
    (hε : Summable ε) (hδ : Summable δ)
    (hε_nonneg : ∀ j, 0 ≤ ε j) (hδ_nonneg : ∀ j, 0 ≤ δ j) :
    IsApproxDPKernel (ofProjectiveFamily P hP).kernel R
      (approxDPBudgetInfinite ε δ).1 (approxDPBudgetInfinite ε δ).2 :=
  isApproxDP_of_finite_prefix_budgets (ofProjectiveFamily P hP)
    ε δ hpriv hε hδ hε_nonneg hδ_nonneg

end InfiniteTranscript
end FormalDP
