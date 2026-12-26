import FormalDP.Privacy.Composition

/-! Adaptive composition with arbitrary measurable histories and outputs. -/

open FormalDP MeasureTheory ProbabilityTheory

variable {X U Y : Type*} [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace Y]
    {n k : ℕ} {ρ σ : ℝ} (M : Mechanism X U n)

example (A : Kernel (Dataset X n × U) Y) [IsMarkovKernel A] (hM : IsZCDP M ρ)
    (h : ∀ S T, Adjacent S T → ∀ a : RenyiOrder, ∀ᵐ z ∂M.kernel S,
      renyiDivergence a (A (S,z)) (A (T,z)) ≤ ((a : ℝ) * σ : ℝ)) :
    IsZCDP (adaptiveMechanism M A) (ρ + σ) :=
  isZCDP_adaptiveMechanism_ae M A ρ σ hM h

-- Echoing the first output has zero additional cost.
example (hM : IsZCDP M ρ) :
    IsZCDP (adaptiveMechanism M (Kernel.deterministic Prod.snd measurable_snd)) ρ := by
  simpa using isZCDP_adaptiveMechanism M (Kernel.deterministic Prod.snd measurable_snd)
    ρ 0 hM (fun z S T _ a => by
      simp [mechanismAtHistory, Kernel.deterministic_apply, renyiDivergence_self])

variable (Z : ℕ → Type*) [∀ j, MeasurableSpace (Z j)]

example (A : AdaptiveStages (X := X) (n := n) Z 0) [∀ j, IsMarkovKernel (A j)] :
    IsZCDP (runAdaptive Z 0 A) 0 := by
  simpa using runAdaptive_isZCDP Z 0 A (fun _ => 0) (fun j => Fin.elim0 j)

example (A : AdaptiveStages (X := X) (n := n) Z k) [∀ j, IsMarkovKernel (A j)]
    (b : Fin k → ℝ) (h : ∀ j h, IsZCDP (mechanismAtHistory (A j) h) (b j))
    (f : AdaptiveHistory Z k → Y) (hf : Measurable f) :
    IsZCDP ((runAdaptive Z k A).postprocess f hf) (∑ j, b j) :=
  runAdaptive_postprocess_isZCDP Z k A b h f hf

-- The bound is indexed by the distribution of each actual prefix.
example (A : AdaptiveStages (X := X) (n := n) Z k) [∀ j, IsMarkovKernel (A j)]
    (b : Fin k → ℝ) (h : ∀ j S T, Adjacent S T → ∀ a : RenyiOrder,
      ∀ᵐ z ∂(runAdaptivePrefix Z A j).kernel S,
        renyiDivergence a (A j (S,z)) (A j (T,z)) ≤ ((a : ℝ) * b j : ℝ)) :
    IsZCDP (runAdaptive Z k A) (∑ j, b j) :=
  runAdaptive_isZCDP_ae Z k A b h

-- Neither adjacency symmetry nor a measurable-space restriction is required.
example {K : Kernel X U} [IsMarkovKernel K] {R : X → X → Prop}
    (A : Kernel (X × U) Y) [IsMarkovKernel A] (h : IsZCDPKernel K R ρ)
    (hs : ∀ x y, R x y → ∀ a : RenyiOrder, ∀ᵐ z ∂K x,
      renyiDivergence a (A (x,z)) (A (y,z)) ≤ ((a : ℝ) * σ : ℝ)) :
    IsZCDPKernel (K ⊗ₖ A) R (ρ + σ) :=
  h.adaptive_ae A hs

-- The first release is always false. A second stage that reveals the bit
-- on the unreachable true history cannot satisfy the old uniform hypothesis.
section Unreachable
private noncomputable def first : Mechanism Bool Bool 1 :=
  Mechanism.deterministic (fun _ => false) measurable_const

private noncomputable def branch : Kernel (Dataset Bool 1 × Bool) Bool :=
  Kernel.deterministic (fun p => p.2 && p.1 0) (measurable_of_countable _)

private instance : IsMarkovKernel branch := by unfold branch; infer_instance

example : IsZCDP (adaptiveMechanism first branch) 0 := by
  have h : IsZCDP first 0 := by
    intro S T _ a
    simp [first, Mechanism.deterministic_apply, renyiDivergence_self]
  rw [← add_zero (0 : ℝ)]
  apply isZCDP_adaptiveMechanism_ae first branch 0 0 h
  intro S T _ a
  simp [first, Mechanism.deterministic_apply, branch,
    Kernel.deterministic_apply, renyiDivergence_self]

example (b : ℝ) : ¬ IsZCDP (mechanismAtHistory branch true) b := by
  intro h
  have ha : Adjacent (fun _ : Fin 1 => false) (fun _ => true) :=
    ⟨0, by decide, fun j hj => (hj (Subsingleton.elim j 0)).elim⟩
  have hc := h.absolutelyContinuous _ _ _ ha
  simp only [mechanismAtHistory, Kernel.comap_apply, branch, Kernel.deterministic_apply,
    Bool.true_and] at hc
  have hz := hc (s := {false}) (by simp)
  simp at hz
end Unreachable
