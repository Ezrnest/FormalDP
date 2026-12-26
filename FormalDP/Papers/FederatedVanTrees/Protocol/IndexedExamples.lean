import FormalDP.PrivateStatistics.AuxiliaryPrivacy
import FormalDP.Probability.IndexedKernels

/-!
# Privacy of record-level protocols without a private history

For the three examples of Section II, use the actual local message
kernels, which can have a different codomain for each time and site.
The response can be any randomized function of the public record.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP
open HiddenProtocol (Family)
namespace IndexedProtocol

variable {ι : Type*} {n : ι → ℕ}
    {X : (i : ι) → Fin (n i) → Type*} [∀ i j, MeasurableSpace (X i j)]
    {G : Type*} {H M : ℕ → ι → Type*} {A : ℕ → Type*}
    [MeasurableSpace G] [∀ t i, MeasurableSpace (H t i)]
    [∀ t i, MeasurableSpace (M t i)] [∀ t, MeasurableSpace (A t)]
    (P : IndexedProtocol G (fun i => ∀ j, X i j) H M A)
local notation "Data" => RecordData X
local notation "Hist" => IndexedHistory G (IndexedBatch M A)
local notation "Stage" => IndexedState G H M A

/-- The public message at the specified history. -/
def message [∀ t i, Unique (H t i)] (t : ℕ) (i : ι) (g : Hist t) :
    Kernel (∀ j, X i j) (M t i) :=
  ((P.localStep t i).comap (fun d => (g,d,default)) (by fun_prop)).map Prod.fst

instance [∀ t i, Unique (H t i)] (t : ℕ) (i : ι) (g : Hist t) :
    IsMarkovKernel (P.message t i g) :=
  Kernel.IsMarkovKernel.map _ measurable_fst

/-- An arbitrary family of history-dependent messages and server responses,
without requiring a common null symbol or a common output type. -/
def withoutHistory (ν : ProbabilityMeasure G)
    (K : (t : ℕ) → (i : ι) → Kernel (Hist t × (∀ j, X i j)) (M t i))
    [∀ t i, IsMarkovKernel (K t i)]
    (S : (t : ℕ) → Kernel (Hist t × Family (M t)) (A t)) [∀ t, IsMarkovKernel (S t)] :
    IndexedProtocol G (fun i => ∀ j, X i j) (fun _ _ => Unit) M A where
  publicLaw := ν
  initial := fun _ => Kernel.const _ (Measure.dirac ())
  initial_markov := by intros; infer_instance
  localStep := fun t i => ((K t i).comap (fun z => (z.1,z.2.1)) (by fun_prop)).map
    (fun m => (m,()))
  local_markov := by intros; exact Kernel.IsMarkovKernel.map _ (by fun_prop)
  server := S
  server_markov := by intros; infer_instance

theorem withoutHistory_message (ν : ProbabilityMeasure G)
    (K : (t : ℕ) → (i : ι) → Kernel (Hist t × (∀ j, X i j)) (M t i))
    [∀ t i, IsMarkovKernel (K t i)]
    (S : (t : ℕ) → Kernel (Hist t × Family (M t)) (A t)) [∀ t, IsMarkovKernel (S t)]
    (t : ℕ) (i : ι) (g : Hist t) (d : ∀ j, X i j) :
    (withoutHistory ν K S).message t i g d = K t i (g,d) := by
  let f := fun m : M t i => (m,())
  have hf : Measurable f := by unfold f; fun_prop
  dsimp only [message, withoutHistory]
  rw [Kernel.map_apply _ measurable_fst, Kernel.comap_apply, Kernel.map_apply _ hf,
    Kernel.comap_apply, Measure.map_map measurable_fst hf,
    show Prod.fst ∘ f = id from rfl, Measure.map_id]

variable [∀ t i, Unique (H t i)]

theorem localStep_eq (t : ℕ) (i : ι) (g : Hist t) (d : ∀ j, X i j) (h : H t i) :
    P.localStep t i (g,d,h) =
      (P.message t i g d).map (fun m => (m,default)) := by
  rw [Subsingleton.elim h default, message, Kernel.map_apply _ measurable_fst, Kernel.comap_apply,
    Measure.map_map (show Measurable (fun m : M t i => (m,(default : H (t+1) i))) by fun_prop)
      measurable_fst,
    show (fun m : M t i => (m,(default : H (t+1) i))) ∘ Prod.fst = id from
      funext fun _ => Prod.ext rfl (Subsingleton.elim _ _), Measure.map_id]

variable [Fintype ι]

theorem initial_eq (x y : Data) :
    P.stateLaw x 0 = P.stateLaw y 0 := by
  rw [stateLaw, stateLaw]
  refine congrArg (Measure.bind _) (funext fun g => ?_)
  have he (d : Data) : P.startLaw d g =
      Measure.dirac (start (M := M) (A := A) (H := H) g default) := by
    have hu : start (M := M) (A := A) (H := H) g =
        fun _ : Family (H 0) => start (M := M) (A := A) (H := H) g default :=
      funext fun _ => congrArg _ (Subsingleton.elim _ _)
    rw [startLaw, hu]
    simp
  rw [he, he]

/-- At fixed history only the changed site's message incurs cost. -/
theorem draw_divergence_le (t : ℕ) (i : ι) (x y : Data) (s : Stage t) (b : ℝ)
    (hi : RecordAdjacent (x i) (y i)) (hxy : ∀ j, j ≠ i → x j = y j)
    (h : IsSampleZCDP (P.message t i s.1) b) (a : RenyiOrder) :
    renyiDivergence a (P.drawKernel x t s) (P.drawKernel y t s) ≤ ((a : ℝ) * b : ℝ) := by
  let R := fun (d : Data) (j : ι) => P.localStep t j (s.1,d j,s.2 j)
  change renyiDivergence a (Measure.pi (R x)) (Measure.pi (R y)) ≤ _
  rw [renyiDivergence_pi_single a _ _ i (fun j hj => by simp only [R,hxy j hj])]
  unfold R
  rw [P.localStep_eq, P.localStep_eq t i s.1 (y i)]
  exact (renyiDivergence_map_le a _ _ _ (by fun_prop)).trans (h _ _ hi a)

/-- The server response and the new state are obtained by common post-processing. -/
theorem step_divergence_le (t : ℕ) (i : ι) (x y : Data) (s : Stage t) (b : ℝ)
    (hi : RecordAdjacent (x i) (y i)) (hxy : ∀ j, j ≠ i → x j = y j)
    (h : IsSampleZCDP (P.message t i s.1) b) (a : RenyiOrder) :
    renyiDivergence a (P.stepKernel x t s) (P.stepKernel y t s) ≤ ((a : ℝ) * b : ℝ) := by
  rw [stepKernel, stepKernel, Kernel.comp_apply, Kernel.comp_apply, Kernel.prod_apply,
    Kernel.prod_apply, Kernel.id_apply]
  refine (renyiDivergence_kernel_le a _ _ _).trans ?_
  rw [Measure.dirac_prod, Measure.dirac_prod]
  exact (renyiDivergence_map_le a _ _ _ measurable_prodMk_left).trans
    (P.draw_divergence_le t i x y s b hi hxy h a)

/-- History-conditional privacy of the local mechanisms through time T. -/
def LocalBudgets (T : ℕ) (b : ℕ → ι → ℝ) : Prop :=
  ∀ t, t < T → ∀ i (x : Data), ∀ᵐ g ∂P.publicAt x t, IsSampleZCDP (P.message t i g) (b t i)

/-- Roundwise composition, retaining even the dummy private states and
the entire server record. Reverse absolute continuity follows by applying
the previous prefix bound to the reversed adjacent pair. -/
theorem stateLaw_budget (T : ℕ) (b : ℕ → ι → ℝ) (h : P.LocalBudgets T b) (i : ι)
    (x y : Data) (hi : RecordAdjacent (x i) (y i)) (hxy : ∀ j, j ≠ i → x j = y j)
    (a : RenyiOrder) :
    renyiDivergence a (P.stateLaw x T) (P.stateLaw y T) ≤
      ((a : ℝ) * ∑ t ∈ Finset.range T, b t i : ℝ) := by
  induction T generalizing x y with
  | zero => simp [P.initial_eq x y, renyiDivergence_self]
  | succ t ih =>
    have h' : P.LocalBudgets t b :=
      fun r hr => h r (Nat.lt_succ_of_lt hr)
    have hQP : P.stateLaw y t ≪ P.stateLaw x t :=
      ((renyiDivergence_le_iff_ac_integral a _ _ _).mp
        (ih h' y x hi.symm (fun j hj => (hxy j hj).symm))).1
    rw [stateLaw, stateLaw, ← funext (P.stepKernel_apply x t), ← funext (P.stepKernel_apply y t),
      Finset.sum_range_succ, mul_add]
    refine renyiDivergence_bind_adaptive_ae_le a _ _ hQP _ _ _ _ (ih h' x y hi hxy) ?_
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable (h t (Nat.lt_succ_self t) i x)]
      with s hs
    exact P.step_divergence_le t i x y s _ hi hxy hs a

/-- `ex:roundwise-protocol` (II.2). All clients may participate in
every round, with arbitrary public post-processing and sample reuse. -/
theorem roundwise_zcdp (T : ℕ) (b : ℕ → ι → ℝ) (h : P.LocalBudgets T b) :
    IsRecordPrivate (P.publicKernel T) (fun i => ∑ t ∈ Finset.range T, b t i) := by
  intro i x y hi hxy a
  exact (renyiDivergence_map_le a (P.stateLaw x T) (P.stateLaw y T) _ measurable_fst).trans
    (P.stateLaw_budget T b h i x y hi hxy a)

/-- The active mechanism has the advertised privacy, while all other
sites emit a deterministic null symbol. This only constrains histories
that can arise under the indicated fixed inputs. -/
def Sequential {T : ℕ} (who : Fin T → ι) (cost : Fin T → ℝ) : Prop :=
  ∀ (t : Fin T) (x : Data), ∀ᵐ g ∂P.publicAt x t.val,
    IsSampleZCDP (P.message t.val (who t) g) (cost t) ∧
    ∀ j, j ≠ who t → ∃ z, ∀ d, P.message t.val j g d = Measure.dirac z

/-- `ex:ordered-sequential-protocol` (II.3). The same client can appear
many times or never, with only its own active positions charged. -/
theorem ordered_zcdp [DecidableEq ι] {T : ℕ} (who : Fin T → ι) (cost : Fin T → ℝ)
    (h : P.Sequential who cost) :
    IsRecordPrivate (P.publicKernel T) (fun i => ∑ t : Fin T with who t = i, cost t) := by
  let b := fun (t : ℕ) (i : ι) =>
    if h : t < T then (if who ⟨t,h⟩ = i then cost ⟨t,h⟩ else 0) else 0
  have he (i : ι) : ∑ t : Fin T with who t = i, cost t =
      ∑ t ∈ Finset.range T, b t i := by
    rw [Finset.sum_filter, Finset.sum_fin_eq_sum_range]
  simp_rw [he]
  refine P.roundwise_zcdp T b ?_
  intro t ht i x
  filter_upwards [h ⟨t,ht⟩ x] with g hg
  rw [show b t i = _ from dite_eq_left ht]
  split
  next hi => subst i; exact hg.1
  next hi =>
    intro d e _ a
    obtain ⟨_,hz⟩ := hg.2 i (Ne.symm hi)
    rw [hz, hz e, renyiDivergence_self]
    simp

/-- `ex:one-pass-sequential` (II.1). Any fixed permutation of the
clients costs exactly the advertised per-client budget as an upper bound. -/
theorem one_pass_zcdp {T : ℕ} (order : Fin T ≃ ι) (ρ : ι → ℝ)
    (h : P.Sequential order (fun t => ρ (order t))) :
    IsRecordPrivate (P.publicKernel T) ρ := by
  classical
  simpa only [Finset.sum_filter, Equiv.apply_eq_iff_eq_symm_apply, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Equiv.apply_symm_apply] using
    P.ordered_zcdp order (fun t => ρ (order t)) h

end IndexedProtocol
end FormalDP
end
