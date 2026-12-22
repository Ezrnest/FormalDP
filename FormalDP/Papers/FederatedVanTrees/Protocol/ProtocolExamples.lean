import FormalDP.PrivateStatistics.RoundFederation
import FormalDP.Papers.FederatedVanTrees.Protocol.IndexedExamples

/-!
# Privacy of the three public-history protocols

There is no private history in these examples. The message offered to
the privacy hypothesis excludes the dummy state. Conditions on histories
hold almost surely at each data input. The public server is unrestricted.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP
open HiddenProtocol
variable {ι : Type*} [Fintype ι] {G M A : Type*}
    [MeasurableSpace G] [MeasurableSpace M] [MeasurableSpace A]
    {X H : ι → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (H i)]
    {n : ι → ℕ}

namespace RoundProtocol
variable (P : RoundProtocol G (fun i => Dataset (X i) (n i)) H M A)
local notation "Data" => Family (fun i => Dataset (X i) (n i))
local notation "Hist" => History G (Batch ι M A)

local notation "Stage" => Configuration G (Batch ι M A) H

variable [∀ i, Unique (H i)]

/-- The actual public message mechanism of one client with the history fixed. -/
def message (t : ℕ) (i : ι) (g : Hist t) : Mechanism (X i) M (n i) where
  kernel := ((P.localStep t i).comap (fun d => (g,d,default)) (by fun_prop)).map Prod.fst
  markov := Kernel.IsMarkovKernel.map _ measurable_fst

/-- Build a protocol with no private history directly from the message
and public server kernels in the examples. -/
def withoutHistory (ν : ProbabilityMeasure G) (null : M) (blank : A)
    (K : (t : ℕ) → (i : ι) → Kernel (Hist t × Dataset (X i) (n i)) M)
    [∀ t i, IsMarkovKernel (K t i)]
    (S : (t : ℕ) → Kernel (Hist t × (ι → M)) A) [∀ t, IsMarkovKernel (S t)] :
    RoundProtocol G (fun i => Dataset (X i) (n i)) (fun _ => Unit) M A where
  publicLaw := ν
  null := null
  blank := blank
  initial := fun _ => Kernel.const _ (Measure.dirac ())
  initial_markov := by intros; infer_instance
  localStep := fun t i => ((K t i).comap (fun z => (z.1,z.2.1)) (by fun_prop)).map
    (fun m => (m,()))
  local_markov := by intros; exact Kernel.IsMarkovKernel.map _ (by fun_prop)
  server := S
  server_markov := by intros; infer_instance

omit [Fintype ι] in
theorem withoutHistory_message (ν : ProbabilityMeasure G) (null : M) (blank : A)
    (K : (t : ℕ) → (i : ι) → Kernel (Hist t × Dataset (X i) (n i)) M)
    [∀ t i, IsMarkovKernel (K t i)]
    (S : (t : ℕ) → Kernel (Hist t × (ι → M)) A) [∀ t, IsMarkovKernel (S t)]
    (t : ℕ) (i : ι) (g : Hist t) (d : Dataset (X i) (n i)) :
    ((withoutHistory ν null blank K S).message t i g).kernel d = K t i (g,d) := by
  exact IndexedProtocol.withoutHistory_message (X := fun i (_ : Fin (n i)) => X i)
    (M := fun _ _ => M) (A := fun _ => A) ν K S t i g d

omit [Fintype ι] in
theorem localStep_eq (t : ℕ) (i : ι) (g : Hist t) (d : Dataset (X i) (n i)) (h : H i) :
    P.localStep t i (g,d,h) =
      ((P.message t i g).kernel d).map (fun m => (m,default)) := by
  exact IndexedProtocol.localStep_eq (X := fun i (_ : Fin (n i)) => X i)
    P.asIndexed t i g d h

/-- At a realized history only the changed site's message incurs cost. -/
theorem draw_divergence_le (t : ℕ) (i : ι) (x y : Data) (s : Stage t) (b : ℝ)
    (hi : Adjacent (x i) (y i)) (hxy : ∀ j, j ≠ i → x j = y j)
    (h : FormalDP.IsZCDP (P.message t i s.1) b) (a : RenyiOrder) :
    renyiDivergence a (P.drawKernel x t s) (P.drawKernel y t s) ≤ ((a : ℝ) * b : ℝ) := by
  exact IndexedProtocol.draw_divergence_le (X := fun i (_ : Fin (n i)) => X i)
    P.asIndexed t i x y s b hi hxy h a

omit [∀ i, Unique (H i)] in
theorem stateLaw_step (x : Data) (t : ℕ) :
    P.stateLaw x (t+1) =
      (P.stateLaw x t ⊗ₘ P.drawKernel x t).bind (P.finishKernel t) := by
  rw [stateLaw, step, Measure.compProd_eq_comp_prod]
  exact (Measure.bind_bind (Kernel.aemeasurable _) (Kernel.aemeasurable _)).symm

/-- History-conditional privacy of the local mechanisms through time T. -/
def LocalBudgets (T : ℕ) (b : ℕ → ι → ℝ) : Prop :=
  ∀ t, t < T → ∀ i (x : Data), ∀ᵐ g ∂P.publicAt x t, FormalDP.IsZCDP (P.message t i g) (b t i)

/-- Roundwise composition, retaining even the dummy private states and
the entire server record. Reverse absolute continuity follows by applying
the previous prefix bound to the reversed adjacent pair. -/
theorem stateLaw_budget (T : ℕ) (b : ℕ → ι → ℝ) (h : P.LocalBudgets T b) (i : ι)
    (x y : Data) (hi : Adjacent (x i) (y i)) (hxy : ∀ j, j ≠ i → x j = y j)
    (a : RenyiOrder) :
    renyiDivergence a (P.stateLaw x T) (P.stateLaw y T) ≤
      ((a : ℝ) * ∑ t ∈ Finset.range T, b t i : ℝ) := by
  rw [← P.asIndexed_stateLaw x, ← P.asIndexed_stateLaw y]
  refine IndexedProtocol.stateLaw_budget (X := fun i (_ : Fin (n i)) => X i)
    P.asIndexed T b ?_ i x y hi hxy a
  intro t ht j z
  rw [P.asIndexed_publicAt]
  exact h t ht j z

/-- `ex:roundwise-protocol` (II.2). All clients may participate in
every round, with arbitrary public post-processing and sample reuse. -/
theorem roundwise_zcdp (T : ℕ) (b : ℕ → ι → ℝ) (h : P.LocalBudgets T b) :
    P.IsZCDP T (fun i => ∑ t ∈ Finset.range T, b t i) := by
  intro i x y hi hxy a
  exact (renyiDivergence_map_le a (P.stateLaw x T) (P.stateLaw y T) _ measurable_fst).trans
    (P.stateLaw_budget T b h i x y hi hxy a)

/-- The active mechanism has the advertised privacy, while all other
sites emit a deterministic null symbol. This only constrains histories
that can arise under the indicated fixed inputs. -/
def Sequential {T : ℕ} (who : Fin T → ι) (cost : Fin T → ℝ) : Prop :=
  ∀ (t : Fin T) (x : Data), ∀ᵐ g ∂P.publicAt x t.val,
    FormalDP.IsZCDP (P.message t.val (who t) g) (cost t) ∧
    ∀ j, j ≠ who t → ∀ d, (P.message t.val j g).kernel d = Measure.dirac P.null

/-- `ex:ordered-sequential-protocol` (II.3). The same client can appear
many times or never, with only its own active positions charged. -/
theorem ordered_zcdp [DecidableEq ι] {T : ℕ} (who : Fin T → ι) (cost : Fin T → ℝ)
    (h : P.Sequential who cost) :
    P.IsZCDP T (fun i => ∑ t : Fin T with who t = i, cost t) := by
  intro i x y hi hxy a
  rw [← P.asIndexed_publicAt x, ← P.asIndexed_publicAt y]
  refine IndexedProtocol.ordered_zcdp (X := fun i (_ : Fin (n i)) => X i)
    P.asIndexed who cost ?_ i x y hi hxy a
  intro t z
  rw [P.asIndexed_publicAt]
  filter_upwards [h t z] with g hg
  exact ⟨hg.1,fun j hj => ⟨P.null,hg.2 j hj⟩⟩

/-- `ex:one-pass-sequential` (II.1). Any fixed permutation of the
clients costs exactly the advertised per-client budget as an upper bound. -/
theorem one_pass_zcdp {T : ℕ} (order : Fin T ≃ ι) (ρ : ι → ℝ)
    (h : P.Sequential order (fun t => ρ (order t))) :
    P.IsZCDP T ρ := by
  classical
  simpa only [Finset.sum_filter, Equiv.apply_eq_iff_eq_symm_apply, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Equiv.apply_symm_apply] using
    P.ordered_zcdp order (fun t => ρ (order t)) h


end RoundProtocol
end FormalDP
end
