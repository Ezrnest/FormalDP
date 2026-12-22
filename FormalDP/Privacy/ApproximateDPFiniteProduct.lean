import FormalDP.Privacy.ApproximateDPComposition
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Privacy / finite independent products

This file packages a finite family of same-output mechanisms as a mechanism
whose output is the function space `Fin k → Z`.  The construction recursively
uses the binary kernel product and maps the final nested pair through `Fin.snoc`.
Consequently the measurable structure is the canonical Pi structure, rather
than a recursively defined measurable type, and the interface can be consumed
directly by vector-valued releases.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace FormalDP

variable {D Z W : Type*} [MeasurableSpace D] [MeasurableSpace Z]
  [MeasurableSpace W] {n : ℕ}

namespace Mechanism

/-! ## Measurable assembly of the final coordinate -/

theorem measurable_finSnoc {k : ℕ} :
    Measurable (fun p : (Fin k → Z) × Z =>
      Fin.snoc (α := fun _ : Fin (k + 1) => Z) p.1 p.2) := by
  refine measurable_pi_lambda _ ?_
  intro i
  refine Fin.lastCases ?_ ?_ i
  · simpa only [Fin.snoc_last] using
      (measurable_snd : Measurable (fun p : (Fin k → Z) × Z => p.2))
  · intro j
    simpa only [Fin.snoc_castSucc] using
      (Measurable.eval (measurable_fst :
        Measurable (fun p : (Fin k → Z) × Z => p.1)) (a := j))

/-! ## Explicit finite product -/

/-- Recursively combine a finite family of same-output mechanisms.

The zero-coordinate output is the unique function on `Fin 0`; at a successor
stage the prefix and last coordinate are independently combined and then
assembled into a function on `Fin (k + 1)` by `Fin.snoc`. -/
def finiteProd : (k : ℕ) → (Fin k → Mechanism D Z n) →
    Mechanism D (Fin k → Z) n
  | 0, _ =>
      Mechanism.deterministic (fun _ => fun i => Fin.elim0 i) measurable_const
  | k + 1, M =>
      ((finiteProd k (fun i => M i.castSucc)).prod (M (Fin.last k))).postprocess
        (fun p => Fin.snoc (α := fun _ : Fin (k + 1) => Z) p.1 p.2)
        measurable_finSnoc

end Mechanism

/-! ## Pure-DP composition -/

/-- A finite family of independent pure-DP mechanisms composes with the sum
of its coordinate budgets.  The output is the canonical function space
`Fin k → Z`, so no measurable-equivalence side condition is hidden in the
statement. -/
theorem isApproxDP_mechanism_finiteProd_pure :
    ∀ (k : ℕ) (M : Fin k → Mechanism D Z n) (ε : Fin k → ℝ),
      (∀ i, IsApproxDP (M i) (ε i) 0) →
        IsApproxDP (Mechanism.finiteProd k M) (∑ i, ε i) 0
  | 0, _, _, _ => by
      simpa [Mechanism.finiteProd] using
        (isApproxDP_constant (X := D) (Z := (Fin 0 → Z))
          (fun i => Fin.elim0 i) 0 0 (by norm_num) (by norm_num))
  | k + 1, M, ε, hM => by
      have hprefix :
          IsApproxDP (Mechanism.finiteProd k (fun i => M i.castSucc))
            (∑ i : Fin k, ε i.castSucc) 0 :=
        isApproxDP_mechanism_finiteProd_pure k
          (fun i => M i.castSucc) (fun i => ε i.castSucc)
          (fun i => hM i.castSucc)
      have hprod := isApproxDP_mechanism_prod_pure
        (Mechanism.finiteProd k (fun i => M i.castSucc)) (M (Fin.last k))
        hprefix (hM (Fin.last k))
      have hpost := IsApproxDP.postprocess _ hprod
        (fun p : (Fin k → Z) × Z =>
          Fin.snoc (α := fun _ : Fin (k + 1) => Z) p.1 p.2)
        (Mechanism.measurable_finSnoc (Z := Z) (k := k))
      simpa [Mechanism.finiteProd, Fin.sum_univ_castSucc] using hpost

/-! The same construction also supports nonzero additive defects.  The
    accumulated defect is kept in the explicit affine budget object from the
    sequential-composition interface, so the ordering of the finite family
    and the exponential transport factors remain visible. -/

theorem isApproxDP_mechanism_finiteProd
    : ∀ (k : ℕ) (M : Fin k → Mechanism D Z n)
      (ε δ : Fin k → ℝ),
      (∀ i, 0 ≤ δ i) →
      (∀ i, IsApproxDP (M i) (ε i) (δ i)) →
      IsApproxDP (Mechanism.finiteProd k M)
        (approxDPBudgetFin k ε δ).1 (approxDPBudgetFin k ε δ).2
  | 0, _, _, _, _, _ => by
      simpa [Mechanism.finiteProd, approxDPBudgetFin] using
        (isApproxDP_constant (X := D) (Z := (Fin 0 → Z))
          (fun i => Fin.elim0 i) 0 0 (by norm_num) (by norm_num))
  | k + 1, M, ε, δ, hδ, hM => by
      let ε' : Fin k → ℝ := fun i => ε i.castSucc
      let δ' : Fin k → ℝ := fun i => δ i.castSucc
      have hprefix :
          IsApproxDP (Mechanism.finiteProd k (fun i => M i.castSucc))
            (approxDPBudgetFin k ε' δ').1
            (approxDPBudgetFin k ε' δ').2 :=
        isApproxDP_mechanism_finiteProd k
          (fun i => M i.castSucc) ε' δ'
          (fun i => hδ i.castSucc) (fun i => hM i.castSucc)
      have hprefixδ : 0 ≤ (approxDPBudgetFin k ε' δ').2 :=
        approxDPBudgetFin_nonneg_delta k ε' δ'
          (fun i => hδ i.castSucc)
      have hprod := isApproxDP_mechanism_prod
        (Mechanism.finiteProd k (fun i => M i.castSucc)) (M (Fin.last k))
        (hδ₁ := hprefixδ) (hδ₂ := hδ (Fin.last k)) hprefix
        (hM (Fin.last k))
      have hpost := IsApproxDP.postprocess _ hprod
        (fun p : (Fin k → Z) × Z =>
          Fin.snoc (α := fun _ : Fin (k + 1) => Z) p.1 p.2)
        (Mechanism.measurable_finSnoc (Z := Z) (k := k))
      simpa [Mechanism.finiteProd, approxDPBudgetFin, approxDPBudgetStep,
        ε', δ'] using hpost

namespace Kernel

/-- Recursively combine a finite family of common-input kernels.  The output
is the canonical function space `Fin k → Z`; the zero-coordinate case is a
deterministic empty function. -/
def finiteProd : (k : ℕ) → (Fin k → Kernel D Z) → Kernel D (Fin k → Z)
  | 0, _ => Kernel.deterministic (fun _ => fun i => Fin.elim0 i) measurable_const
  | k + 1, K =>
      ((finiteProd k (fun i => K i.castSucc)).prod (K (Fin.last k))).map
        (fun p => Fin.snoc (α := fun _ : Fin (k + 1) => Z) p.1 p.2)

theorem finiteProd_isMarkov : ∀ (k : ℕ) (K : Fin k → Kernel D Z),
    (∀ i, IsMarkovKernel (K i)) → IsMarkovKernel (finiteProd k K)
  | 0, _, _ => by
      change IsMarkovKernel (Kernel.deterministic
        (fun _ : D => fun i : Fin 0 => Fin.elim0 i) measurable_const)
      infer_instance
  | k + 1, K, hK => by
      letI : IsMarkovKernel (finiteProd k (fun i => K i.castSucc)) :=
        finiteProd_isMarkov k (fun i => K i.castSucc) (fun i => hK i.castSucc)
      letI : IsMarkovKernel (K (Fin.last k)) := hK (Fin.last k)
      exact Kernel.IsMarkovKernel.map _
        (Mechanism.measurable_finSnoc (Z := Z) (k := k))

@[simp] theorem finiteProd_succ_apply
    (k : ℕ) (K : Fin (k + 1) → Kernel D Z)
    (hmarkov : ∀ i, IsMarkovKernel (K i)) (x : D) :
    finiteProd (k + 1) K x =
      (((finiteProd k (fun i => K i.castSucc)) x).prod
        ((K (Fin.last k)) x)).map
        (fun p : (Fin k → Z) × Z =>
          Fin.snoc (α := fun _ : Fin (k + 1) => Z) p.1 p.2) := by
  letI : IsMarkovKernel (finiteProd k (fun i => K i.castSucc)) :=
    finiteProd_isMarkov k (fun i => K i.castSucc)
      (fun i => hmarkov i.castSucc)
  letI : IsMarkovKernel (K (Fin.last k)) := hmarkov (Fin.last k)
  rw [finiteProd,
    Kernel.map_apply _ (Mechanism.measurable_finSnoc (Z := Z) (k := k)) x,
    Kernel.prod_apply]

private theorem map_isApproxDPKernel {R : D → D → Prop} {ε δ : ℝ}
    (K : Kernel D Z) [IsMarkovKernel K]
    (hK : IsApproxDPKernel K R ε δ)
    (f : Z → W) (hf : Measurable f) :
    IsApproxDPKernel (K.map f) R ε δ := by
  intro x y hxy A hA
  rw [Kernel.map_apply' K hf x hA, Kernel.map_apply' K hf y hA]
  exact hK x y hxy (f ⁻¹' A) (hf hA)

/-- A finite family of relation-private pure-DP kernels composes with the sum
of its coordinate budgets. -/
theorem isApproxDPKernel_finiteProd_pure
    {R : D → D → Prop} :
    ∀ (k : ℕ) (K : Fin k → Kernel D Z) (ε : Fin k → ℝ),
      (∀ i, IsMarkovKernel (K i)) →
      (∀ i, IsApproxDPKernel (K i) R (ε i) 0) →
        IsApproxDPKernel (finiteProd k K) R (∑ i, ε i) 0
  | 0, K, ε, hmarkov, hK => by
      intro x y hxy A hA
      simp [finiteProd, Kernel.deterministic_apply, approxDPFactor,
        approxDPDefect]
  | k + 1, K, ε, hmarkov, hK => by
      letI : IsMarkovKernel (finiteProd k (fun i => K i.castSucc)) :=
        finiteProd_isMarkov k (fun i => K i.castSucc)
          (fun i => hmarkov i.castSucc)
      letI : IsMarkovKernel (K (Fin.last k)) := hmarkov (Fin.last k)
      have hprefix :
          IsApproxDPKernel (finiteProd k (fun i => K i.castSucc)) R
            (∑ i : Fin k, ε i.castSucc) 0 :=
        isApproxDPKernel_finiteProd_pure k (fun i => K i.castSucc)
          (fun i => ε i.castSucc) (fun i => hmarkov i.castSucc)
          (fun i => hK i.castSucc)
      have hprod := isApproxDPKernel_prod
        (finiteProd k (fun i => K i.castSucc)) (K (Fin.last k))
        (hδ₁ := (show (0 : ℝ) ≤ 0 by rfl))
        (hδ₂ := (show (0 : ℝ) ≤ 0 by rfl)) hprefix (hK (Fin.last k))
      have hpost := map_isApproxDPKernel _ hprod
        (fun p : (Fin k → Z) × Z =>
          Fin.snoc (α := fun _ : Fin (k + 1) => Z) p.1 p.2)
        (Mechanism.measurable_finSnoc (Z := Z) (k := k))
      simpa [finiteProd, Fin.sum_univ_castSucc] using hpost


/-! The same construction supports nonzero additive defects. -/

theorem isApproxDPKernel_finiteProd
    {R : D → D → Prop} :
    ∀ (k : ℕ) (K : Fin k → Kernel D Z) (ε δ : Fin k → ℝ),
      (∀ i, IsMarkovKernel (K i)) →
      (∀ i, 0 ≤ δ i) →
      (∀ i, IsApproxDPKernel (K i) R (ε i) (δ i)) →
        IsApproxDPKernel (finiteProd k K) R
          (approxDPBudgetFin k ε δ).1 (approxDPBudgetFin k ε δ).2
  | 0, K, ε, δ, hmarkov, hδ, hK => by
      intro x y hxy A hA
      simp [finiteProd, Kernel.deterministic_apply, approxDPBudgetFin,
        approxDPFactor, approxDPDefect]
  | k + 1, K, ε, δ, hmarkov, hδ, hK => by
      letI : IsMarkovKernel (finiteProd k (fun i => K i.castSucc)) :=
        finiteProd_isMarkov k (fun i => K i.castSucc)
          (fun i => hmarkov i.castSucc)
      letI : IsMarkovKernel (K (Fin.last k)) := hmarkov (Fin.last k)
      let ε' : Fin k → ℝ := fun i => ε i.castSucc
      let δ' : Fin k → ℝ := fun i => δ i.castSucc
      have hprefix :
          IsApproxDPKernel (finiteProd k (fun i => K i.castSucc)) R
            (approxDPBudgetFin k ε' δ').1
            (approxDPBudgetFin k ε' δ').2 :=
        isApproxDPKernel_finiteProd k (fun i => K i.castSucc) ε' δ'
          (fun i => hmarkov i.castSucc)
          (fun i => hδ i.castSucc)
          (fun i => hK i.castSucc)
      have hprefixδ : 0 ≤ (approxDPBudgetFin k ε' δ').2 :=
        approxDPBudgetFin_nonneg_delta k ε' δ'
          (fun i => hδ i.castSucc)
      have hprod := isApproxDPKernel_prod
        (finiteProd k (fun i => K i.castSucc)) (K (Fin.last k))
        (hδ₁ := hprefixδ) (hδ₂ := hδ (Fin.last k))
        hprefix (hK (Fin.last k))
      have hpost := map_isApproxDPKernel _ hprod
        (fun p : (Fin k → Z) × Z =>
          Fin.snoc (α := fun _ : Fin (k + 1) => Z) p.1 p.2)
        (Mechanism.measurable_finSnoc (Z := Z) (k := k))
      simpa [finiteProd, approxDPBudgetFin, approxDPBudgetStep, ε', δ'] using hpost


end Kernel

/-! ### Equality interfaces for the finite product -/

/-- Componentwise equality of two finite-product input laws gives equality of
the assembled output law.  This is useful when an input statistic is
permutation invariant: the proof does not inspect arbitrary measurable sets
and therefore remains independent of a particular output representation. -/
theorem Kernel.finiteProd_eq_of_forall_eq
    (k : ℕ) (K : Fin k → Kernel D Z)
    [∀ i, IsMarkovKernel (K i)] {x y : D}
    (h : ∀ i, K i x = K i y) :
    Kernel.finiteProd k K x = Kernel.finiteProd k K y := by
  induction k with
  | zero =>
      simp [Kernel.finiteProd, Kernel.deterministic_apply]
  | succ k ih =>
      letI : IsMarkovKernel (Kernel.finiteProd k (fun i => K i.castSucc)) :=
        Kernel.finiteProd_isMarkov k (fun i => K i.castSucc)
          (fun i => inferInstance)
      rw [Kernel.finiteProd_succ_apply k K (fun i => inferInstance) x,
        Kernel.finiteProd_succ_apply k K (fun i => inferInstance) y]
      have hprev : Kernel.finiteProd k (fun i => K i.castSucc) x =
          Kernel.finiteProd k (fun i => K i.castSucc) y :=
        ih (fun i => K i.castSucc) (fun i => h i.castSucc)
      have hlast : K (Fin.last k) x = K (Fin.last k) y := h (Fin.last k)
      rw [hprev, hlast]

/-- The finite product is congruent under componentwise equality, even when
the two component families are presented separately. -/
theorem Kernel.finiteProd_congr
    (k : ℕ) (K L : Fin k → Kernel D Z)
    [∀ i, IsMarkovKernel (K i)] [∀ i, IsMarkovKernel (L i)]
    {x y : D} (h : ∀ i, K i x = L i y) :
    Kernel.finiteProd k K x = Kernel.finiteProd k L y := by
  induction k with
  | zero =>
      simp [Kernel.finiteProd, Kernel.deterministic_apply]
  | succ k ih =>
      letI : IsMarkovKernel (Kernel.finiteProd k (fun i => K i.castSucc)) :=
        Kernel.finiteProd_isMarkov k (fun i => K i.castSucc)
          (fun i => inferInstance)
      letI : IsMarkovKernel (Kernel.finiteProd k (fun i => L i.castSucc)) :=
        Kernel.finiteProd_isMarkov k (fun i => L i.castSucc)
          (fun i => inferInstance)
      rw [Kernel.finiteProd_succ_apply k K (fun i => inferInstance) x,
        Kernel.finiteProd_succ_apply k L (fun i => inferInstance) y]
      have hprev : Kernel.finiteProd k (fun i => K i.castSucc) x =
          Kernel.finiteProd k (fun i => L i.castSucc) y :=
        ih (fun i => K i.castSucc) (fun i => L i.castSucc)
          (fun i => h i.castSucc)
      have hlast : K (Fin.last k) x = L (Fin.last k) y := h (Fin.last k)
      rw [hprev, hlast]

/-- The same congruence principle allows the two kernel families to have
different input spaces.  Only the displayed componentwise law equality is
needed, so this bridge is also suitable for a factorization through a count
profile. -/
theorem Kernel.finiteProd_congr_of_apply_eq
    {D₁ D₂ : Type*} [MeasurableSpace D₁] [MeasurableSpace D₂]
    (k : ℕ) (K : Fin k → Kernel D₁ Z) (L : Fin k → Kernel D₂ Z)
    [∀ i, IsMarkovKernel (K i)] [∀ i, IsMarkovKernel (L i)]
    {x : D₁} {y : D₂} (h : ∀ i, K i x = L i y) :
    Kernel.finiteProd k K x = Kernel.finiteProd k L y := by
  induction k with
  | zero =>
      simp [Kernel.finiteProd, Kernel.deterministic_apply]
  | succ k ih =>
      letI : IsMarkovKernel (Kernel.finiteProd k (fun i => K i.castSucc)) :=
        Kernel.finiteProd_isMarkov k (fun i => K i.castSucc)
          (fun i => inferInstance)
      letI : IsMarkovKernel (Kernel.finiteProd k (fun i => L i.castSucc)) :=
        Kernel.finiteProd_isMarkov k (fun i => L i.castSucc)
          (fun i => inferInstance)
      rw [Kernel.finiteProd_succ_apply k K (fun i => inferInstance) x,
        Kernel.finiteProd_succ_apply k L (fun i => inferInstance) y]
      have hprev : Kernel.finiteProd k (fun i => K i.castSucc) x =
          Kernel.finiteProd k (fun i => L i.castSucc) y :=
        ih (fun i => K i.castSucc) (fun i => L i.castSucc)
          (fun i => h i.castSucc)
      have hlast : K (Fin.last k) x = L (Fin.last k) y := h (Fin.last k)
      rw [hprev, hlast]

/-- The mechanism and kernel finite-product constructors have the same
pointwise kernel.  Exposing this equality lets downstream proofs switch to
the simpler common-input kernel interface without unfolding the recursion. -/
theorem Mechanism.finiteProd_kernel_eq
    (k : ℕ) (M : Fin k → Mechanism D Z n) :
    (Mechanism.finiteProd k M).kernel =
      Kernel.finiteProd k (fun i => (M i).kernel) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      apply Kernel.ext
      intro x
      rw [Mechanism.finiteProd, Mechanism.postprocess_apply,
        Mechanism.prod_apply,
        Kernel.finiteProd_succ_apply k _ (fun i => (M i).markov)]
      rw [ih]

namespace Kernel

/-- The recursive independent kernel product has its actual finite product law. -/
theorem finiteProd_apply_eq_pi
    (k : ℕ) (K : Fin k → Kernel D Z)
    (hK : ∀ i, IsMarkovKernel (K i)) (x : D) :
    Kernel.finiteProd k K x = Measure.pi (fun i => K i x) := by
  induction k with
  | zero =>
      rw [Kernel.finiteProd, Kernel.deterministic_apply,
        Measure.pi_of_empty]
      exact congrArg Measure.dirac (Subsingleton.elim _ _)
  | succ k ih =>
      letI : ∀ i : Fin k, IsMarkovKernel (K i.castSucc) :=
        fun i => hK i.castSucc
      letI : IsMarkovKernel (K (Fin.last k)) := hK (Fin.last k)
      letI : IsMarkovKernel (Kernel.finiteProd k (fun i => K i.castSucc)) :=
        Kernel.finiteProd_isMarkov k (fun i => K i.castSucc)
          (fun i => hK i.castSucc)
      have hprefix := ih (fun i => K i.castSucc) (fun i => hK i.castSucc)
      refine (Measure.pi_eq (μ := fun i : Fin (k + 1) => K i x)
        (μ' := Kernel.finiteProd (k + 1) K x) ?_).symm
      intro s hs
      rw [Kernel.finiteProd_succ_apply k K hK x]
      rw [Measure.map_apply
        (Mechanism.measurable_finSnoc (Z := Z) (k := k))
        (MeasurableSet.univ_pi hs)]
      · have hpre :
            (fun p : (Fin k → Z) × Z =>
              Fin.snoc (α := fun _ : Fin (k + 1) => Z) p.1 p.2) ⁻¹'
              (Set.univ.pi s) =
            (Set.univ.pi (fun i : Fin k => s i.castSucc)) ×ˢ
              s (Fin.last k) := by
          ext p
          simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies,
            Set.mem_prod]
          constructor
          · intro h
            refine ⟨?_, ?_⟩
            intro i
            simpa only [Fin.snoc_castSucc] using h i.castSucc
            simpa only [Fin.snoc_last] using h (Fin.last k)
          · rintro ⟨hprefix', hlast'⟩ i
            refine Fin.lastCases ?_ ?_ i
            · simpa only [Fin.snoc_last] using hlast'
            · intro j
              simpa only [Fin.snoc_castSucc] using hprefix' j
        rw [hpre, Measure.prod_prod, hprefix, Measure.pi_pi]
        rw [Fin.prod_univ_castSucc]

end Kernel

end FormalDP

end
