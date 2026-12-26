import FormalDP.Probability.Kernels

/-!
# Adaptive transcripts and data selection

These are the same history spaces, transition kernels and prefix laws
for zCDP, approximate DP and Gaussian DP. No privacy hypothesis is used.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
namespace FormalDP

section Relations
variable {X Z Y : Type*} [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Y]
    {K : Kernel X Z} [IsMarkovKernel K]

/-- The full two-stage output evaluated at a fixed input. -/
theorem adaptiveKernel_apply (A : Kernel (X × Z) Y) [IsMarkovKernel A] (x : X) :
    (K ⊗ₖ A) x = K x ⊗ₘ A.comap (fun z => (x, z)) (by fun_prop) := by
  ext B hB
  rw [Kernel.compProd_apply hB, Measure.compProd_apply hB]
  rfl

end Relations

section TwoStages
variable {X Z Y : Type*} [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Y]
  {n : ℕ}

/-- Fixing the public history leaves a mechanism on the original dataset. -/
def mechanismAtHistory (A : Kernel (Dataset X n × Z) Y) [IsMarkovKernel A] (z : Z) :
    Mechanism X Y n where
  kernel := A.comap (fun S => (S, z)) (by fun_prop)
  markov := inferInstance

/-- Both releases are retained in the transcript. -/
def adaptiveMechanism (M : Mechanism X Z n) (A : Kernel (Dataset X n × Z) Y)
    [IsMarkovKernel A] : Mechanism X (Z × Y) n where
  kernel := M.kernel ⊗ₖ A
  markov := inferInstance

theorem adaptiveMechanism_apply (M : Mechanism X Z n) (A : Kernel (Dataset X n × Z) Y)
    [IsMarkovKernel A] (S : Dataset X n) :
    (adaptiveMechanism M A).kernel S =
      M.kernel S ⊗ₘ A.comap (fun z => (S, z)) (by fun_prop) :=
  adaptiveKernel_apply (K := M.kernel) A S

end TwoStages

section Finite
/-- The complete ordered history before stage k, with a unique empty history. -/
def AdaptiveHistory (Z : ℕ → Type*) : ℕ → Type _
  | 0 => PUnit
  | k + 1 => AdaptiveHistory Z k × Z k

instance adaptiveHistory_measurable (Z : ℕ → Type*) [∀ j, MeasurableSpace (Z j)] :
    (k : ℕ) → MeasurableSpace (AdaptiveHistory Z k)
  | 0 => inferInstanceAs (MeasurableSpace PUnit)
  | k + 1 => by
      letI := adaptiveHistory_measurable Z k
      exact inferInstanceAs (MeasurableSpace (AdaptiveHistory Z k × Z k))

variable {X : Type*} [MeasurableSpace X] {n : ℕ}
  (Z : ℕ → Type*) [∀ j, MeasurableSpace (Z j)]

/-- Only the k executed stages are supplied; there are no assumptions on later stages. -/
abbrev AdaptiveStages (k : ℕ) :=
  (j : Fin k) → Kernel (Dataset X n × AdaptiveHistory Z j.val) (Z j.val)

/-- Recursively retain each output, so stage j can use the original data and all earlier outputs. -/
def runAdaptive : (k : ℕ) → (A : AdaptiveStages (X := X) (n := n) Z k) →
    [_hmarkov : ∀ j, IsMarkovKernel (A j)] → Mechanism X (AdaptiveHistory Z k) n
  | 0, _, _ => Mechanism.deterministic (fun _ => PUnit.unit) measurable_const
  | k + 1, A, hmarkov => by
      exact @adaptiveMechanism X (AdaptiveHistory Z k) (Z k) _ _ _ n
        (@runAdaptive k (fun j => A j.castSucc) (fun j => hmarkov j.castSucc))
        (A (Fin.last k)) (hmarkov (Fin.last k))

/-- The empty protocol releases only the unique empty transcript. -/
theorem runAdaptive_zero_apply (A : AdaptiveStages (X := X) (n := n) Z 0)
    [hmarkov : ∀ j, IsMarkovKernel (A j)] (S : Dataset X n) :
    (runAdaptive Z 0 A).kernel S = Measure.dirac PUnit.unit := rfl

/-- The recursion uses the last-stage conditional law given the whole prefix transcript. -/
theorem runAdaptive_succ_apply (k : ℕ) (A : AdaptiveStages (X := X) (n := n) Z (k + 1))
    [hmarkov : ∀ j, IsMarkovKernel (A j)] (S : Dataset X n) :
    (runAdaptive Z (k + 1) A).kernel S =
      (runAdaptive Z k (fun j => A j.castSucc) (_hmarkov := fun j => hmarkov j.castSucc)).kernel S
        ⊗ₘ (A (Fin.last k)).comap (fun h => (S, h)) (by fun_prop) := by
  exact @adaptiveMechanism_apply X (AdaptiveHistory Z k) (Z k) _ _ _ n
    (runAdaptive Z k (fun j => A j.castSucc) (_hmarkov := fun j => hmarkov j.castSucc))
    (A (Fin.last k)) (hmarkov (Fin.last k)) S

/-- The actual mechanism that produces the history seen by stage j. -/
def runAdaptivePrefix {k : ℕ} (A : AdaptiveStages (X := X) (n := n) Z k)
    [hmarkov : ∀ j, IsMarkovKernel (A j)] (j : Fin k) :
    Mechanism X (AdaptiveHistory Z j.val) n :=
  runAdaptive Z j.val (fun i => A (Fin.castLE j.isLt.le i))
    (_hmarkov := fun i => hmarkov (Fin.castLE j.isLt.le i))

end Finite

section Selection
/-! Record subsampling and measurable selection of a countable family of
mechanisms. These interfaces construct the actual adaptive second-stage kernel. -/
variable {X Z Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    [MeasurableSpace Y] [MeasurableSpace ι] {n m : ℕ}

/-- Restrict to an injectively indexed block of records. -/
def Mechanism.restrictRecords (M : Mechanism X Y m) (e : Fin m ↪ Fin n) : Mechanism X Y n where
  kernel := M.kernel.comap (fun S => S ∘ e) (by fun_prop)
  markov := inferInstance

omit [MeasurableSpace X] in
theorem adjacent_restrictRecords {S T : Dataset X n} (h : Adjacent S T)
    (e : Fin m ↪ Fin n) : AtMostOneChange (S ∘ e) (T ∘ e) := by
  have hh := (atMostOneChange_iff S T).mpr (Or.inr h)
  intro i j hi hj
  exact e.injective (hh (e i) (e j) hi hj)

/-- The selected kernel depends measurably on both records and public history. -/
def selectedMechanismKernel [Countable ι] [MeasurableSingletonClass ι]
    (M : ι → Mechanism X Y n) (j : Z → ι) (hj : Measurable j) :
    Kernel (Dataset X n × Z) Y where
  toFun q := (M (j q.2)).kernel q.1
  measurable' := by
    have hh : Measurable (fun q : Dataset X n × ι => (M q.2).kernel q.1) :=
      measurable_from_prod_countable_left (fun i => (M i).kernel.measurable)
    exact hh.comp (measurable_fst.prodMk (hj.comp measurable_snd))

instance selectedMechanismKernel_markov [Countable ι] [MeasurableSingletonClass ι]
    (M : ι → Mechanism X Y n) (j : Z → ι) (hj : Measurable j) :
    IsMarkovKernel (selectedMechanismKernel M j hj) where
  isProbabilityMeasure q := by
    change IsProbabilityMeasure ((M (j q.2)).kernel q.1)
    infer_instance

/-- Every fixed history uses exactly the selected mechanism. -/
theorem selectedMechanismKernel_atHistory [Countable ι] [MeasurableSingletonClass ι]
    (M : ι → Mechanism X Y n) (j : Z → ι) (hj : Measurable j) (z : Z) :
    (mechanismAtHistory (selectedMechanismKernel M j hj) z).kernel = (M (j z)).kernel := by
  ext S A hA
  simp [mechanismAtHistory, Kernel.comap_apply, selectedMechanismKernel]

end Selection
end FormalDP
end
