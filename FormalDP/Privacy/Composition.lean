import FormalDP.Probability.Kernels
import FormalDP.Privacy.Renyi
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.RadonNikodym
import FormalDP.Privacy.ZCDP

/-!
# Privacy / Composition

Joint likelihood ratios give adaptive Rényi composition bounds for two-stage releases.
-/

section

/-! Jointly measurable conditional likelihood ratios for adaptive releases.
The output countable-generation interface is satisfied by standard Borel outputs. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace.CountableOrCountablyGenerated X Y]

/-- Pointwise absolute continuity identifies the kernel with its RN-density representation. -/
theorem kernel_withDensity_rnDeriv_eq (K L : Kernel X Y) [IsMarkovKernel K] [IsMarkovKernel L]
    (hac : ∀ x, K x ≪ L x) : L.withDensity (K.rnDeriv L) = K := by
  apply DFunLike.ext
  intro x
  exact Kernel.withDensity_rnDeriv_eq (hac x)

/-- Under a common history law, the jointly measurable kernel derivative is the joint RN derivative. -/
theorem rnDeriv_joint_same_base (P : Measure X) [IsProbabilityMeasure P]
    (K L : Kernel X Y) [IsMarkovKernel K] [IsMarkovKernel L] (hac : ∀ x, K x ≪ L x) :
    (P ⊗ₘ K).rnDeriv (P ⊗ₘ L) =ᵐ[P ⊗ₘ L] fun z => K.rnDeriv L z.1 z.2 := by
  have heq := kernel_withDensity_rnDeriv_eq K L hac
  haveI : IsMarkovKernel (L.withDensity (K.rnDeriv L)) := heq.symm ▸ inferInstance
  have hden := Measure.compProd_withDensity (μ := P) (κ := L) (g := K.rnDeriv L) (Kernel.measurable_rnDeriv K L)
  rw [heq] at hden
  rw [hden]
  exact Measure.rnDeriv_withDensity _ (Kernel.measurable_rnDeriv K L)

/-- The conditional kernel moment equals the moment of its actual probability laws. -/
theorem kernel_likelihood_moment (a : RenyiOrder) (K L : Kernel X Y)
    [IsMarkovKernel K] [IsMarkovKernel L] (x : X) (hac : K x ≪ L x) :
    (∫⁻ y, K.rnDeriv L x y ^ (a : ℝ) ∂L x) = renyiMoment a (K x) (L x) := by
  rw [renyiMoment_of_ac a _ _ hac]
  apply lintegral_congr_ae
  filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := K) (η := L) (a := x)] with y hy
  rw [hy]
/-- Equivalent history laws give the adaptive joint likelihood factorization.
The reverse absolute continuity is available from first-stage zCDP and is explicit here. -/
theorem rnDeriv_adaptive_joint (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hQP : Q ≪ P)
    (K L : Kernel X Y) [IsMarkovKernel K] [IsMarkovKernel L] (hac : ∀ x, K x ≪ L x) :
    (P ⊗ₘ K).rnDeriv (Q ⊗ₘ L) =ᵐ[Q ⊗ₘ L]
      fun z => P.rnDeriv Q z.1 * K.rnDeriv L z.1 z.2 := by
  have hkl : P ⊗ₘ K ≪ P ⊗ₘ L :=
    Measure.AbsolutelyContinuous.rfl.compProd (Filter.Eventually.of_forall hac)
  have hfactor := rnDeriv_compProd hkl Q
  have hconditional := (hQP.compProd_left L) (rnDeriv_joint_same_base P K L hac)
  filter_upwards [hfactor, hconditional] with z hz hc
  rw [hz, hc]
end FormalDP
end

end

section

/-! Two-stage adaptive Rényi bounds. The conditional bound is uniform in the realized history. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace.CountableOrCountablyGenerated X Y]

theorem renyiMoment_adaptive_le (a : RenyiOrder) (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P)
    (K L : Kernel X Y) [IsMarkovKernel K] [IsMarkovKernel L] (hac : ∀ x, K x ≪ L x)
    (C : ℝ≥0∞) (hC : ∀ x, renyiMoment a (K x) (L x) ≤ C) :
    renyiMoment a (P ⊗ₘ K) (Q ⊗ₘ L) ≤ renyiMoment a P Q * C := by
  rw [renyiMoment_of_ac a _ _ (hPQ.compProd (Filter.Eventually.of_forall hac)),
    renyiMoment_of_ac a P Q hPQ]
  calc
    _ = ∫⁻ z, P.rnDeriv Q z.1 ^ (a : ℝ) * K.rnDeriv L z.1 z.2 ^ (a : ℝ) ∂(Q ⊗ₘ L) := by
      apply lintegral_congr_ae
      filter_upwards [rnDeriv_adaptive_joint P Q hQP K L hac] with z hz
      rw [hz, ENNReal.mul_rpow_of_nonneg _ _ (zero_le_one.trans a.property.le)]
    _ = ∫⁻ x, P.rnDeriv Q x ^ (a : ℝ) * renyiMoment a (K x) (L x) ∂Q := by
      rw [Measure.lintegral_compProd (by fun_prop)]
      apply lintegral_congr
      intro x
      dsimp only
      rw [lintegral_const_mul _ (by fun_prop), kernel_likelihood_moment a K L x (hac x)]
    _ ≤ ∫⁻ x, P.rnDeriv Q x ^ (a : ℝ) * C ∂Q :=
      lintegral_mono (fun x => mul_le_mul_right (hC x) _)
    _ = _ := lintegral_mul_const C (by fun_prop)

/-- Additive Rényi costs for an adaptive second stage. Reverse history AC is explicit;
first-stage zCDP supplies it automatically for adjacent datasets. -/
theorem renyiDivergence_adaptive_le (a : RenyiOrder) (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hQP : Q ≪ P)
    (K L : Kernel X Y) [IsMarkovKernel K] [IsMarkovKernel L]
    (b c : ℝ) (hbase : renyiDivergence a P Q ≤ (b : EReal))
    (hstage : ∀ x, renyiDivergence a (K x) (L x) ≤ (c : EReal)) :
    renyiDivergence a (P ⊗ₘ K) (Q ⊗ₘ L) ≤ ((b + c : ℝ) : EReal) := by
  have hPQ := ((renyiDivergence_le_iff_ac_integral a P Q b).mp hbase).1
  have hac x := ((renyiDivergence_le_iff_ac_integral a (K x) (L x) c).mp (hstage x)).1
  rw [renyiDivergence_le_iff_moment] at hbase ⊢
  have h := renyiMoment_adaptive_le a P Q hPQ hQP K L hac
    (ENNReal.ofReal (Real.exp (((a : ℝ) - 1) * c)))
    (fun x => (renyiDivergence_le_iff_moment a (K x) (L x) c).mp (hstage x))
  refine h.trans ((mul_le_mul_left hbase _).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  ring
end FormalDP
end

end

section

/-! Two-stage adaptive composition in `lem:gauss-composition`.
The second stage depends on both the original dataset and the first-stage output. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace FormalDP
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
      M.kernel S ⊗ₘ A.comap (fun z => (S, z)) (by fun_prop) := by
  apply Measure.ext
  intro B hB
  change (M.kernel ⊗ₖ A) S B = _
  rw [Kernel.compProd_apply hB, Measure.compProd_apply hB]
  rfl

/-- Uniform privacy of the history-dependent second mechanism adds to the first-stage budget. -/
theorem isZCDP_adaptiveMechanism [MeasurableSpace.CountableOrCountablyGenerated Z Y]
    (M : Mechanism X Z n) (A : Kernel (Dataset X n × Z) Y) [IsMarkovKernel A]
    (ρ σ : ℝ) (hM : IsZCDP M ρ)
    (hA : ∀ z, IsZCDP (mechanismAtHistory A z) σ) :
    IsZCDP (adaptiveMechanism M A) (ρ + σ) := by
  intro S T hST a
  rw [adaptiveMechanism_apply, adaptiveMechanism_apply]
  have h := renyiDivergence_adaptive_le a (M.kernel S) (M.kernel T)
    (hM.absolutelyContinuous M T S hST.symm)
    (A.comap (fun z => (S, z)) (by fun_prop))
    (A.comap (fun z => (T, z)) (by fun_prop))
    ((a : ℝ) * ρ) ((a : ℝ) * σ) (hM S T hST a)
    (fun z => hA z S T hST a)
  simpa only [mul_add] using h
end FormalDP
end

end

section

/-! Common-mixture Renyi bounds for the conditional output family preceding
`lem:cond-score-operator`. Mixing preserves a uniform component bound. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace FormalDP
variable {T Y : Type*} [MeasurableSpace T] [MeasurableSpace Y]

/-- Retain the common mixing variable, then discard it by data processing. -/
theorem renyiDivergence_mixture_le_countable [MeasurableSpace.CountableOrCountablyGenerated T Y]
    (a : RenyiOrder) (π : Measure T) [IsProbabilityMeasure π]
    (K L : Kernel T Y) [IsMarkovKernel K] [IsMarkovKernel L] (c : ℝ)
    (h : ∀ t, renyiDivergence a (K t) (L t) ≤ (c : EReal)) :
    renyiDivergence a (K ∘ₘ π) (L ∘ₘ π) ≤ (c : EReal) := by
  have hj := renyiDivergence_adaptive_le a π π (Measure.AbsolutelyContinuous.rfl)
    K L 0 c (by simp [renyiDivergence_self]) h
  have hp := renyiDivergence_map_le a (π ⊗ₘ K) (π ⊗ₘ L) Prod.snd measurable_snd
  change renyiDivergence a (π ⊗ₘ K).snd (π ⊗ₘ L).snd ≤ _ at hp
  rw [Measure.snd_compProd, Measure.snd_compProd] at hp
  exact hp.trans (by simpa using hj)

/-- Common mixing preserves a uniform Rényi bound on arbitrary measurable output
spaces. Reduction to the real likelihood statistic removes the joint-RN measurability
restriction used by the adaptive proof. -/
theorem renyiDivergence_mixture_le (a : RenyiOrder) (π : Measure T) [IsProbabilityMeasure π]
    (K L : Kernel T Y) [IsMarkovKernel K] [IsMarkovKernel L] (c : ℝ)
    (h : ∀ t, renyiDivergence a (K t) (L t) ≤ (c : EReal)) :
    renyiDivergence a (K ∘ₘ π) (L ∘ₘ π) ≤ (c : EReal) := by
  let P := K ∘ₘ π
  let Q := L ∘ₘ π
  have hac : P ≪ Q := Measure.AbsolutelyContinuous.comp_left π
    (Filter.Eventually.of_forall fun t =>
      ((renyiDivergence_le_iff_ac_integral a (K t) (L t) c).mp (h t)).1)
  let f := fun y => (P.rnDeriv Q y).toReal
  have hf : Measurable f := (P.measurable_rnDeriv Q).ennreal_toReal
  letI : IsMarkovKernel (K.map f) := Kernel.IsMarkovKernel.map _ hf
  letI : IsMarkovKernel (L.map f) := Kernel.IsMarkovKernel.map _ hf
  have hm := renyiDivergence_mixture_le_countable a π (K.map f) (L.map f) c
    (fun t => by
      rw [Kernel.map_apply _ hf, Kernel.map_apply _ hf]
      exact (renyiDivergence_map_le a (K t) (L t) f hf).trans (h t))
  rw [← Measure.map_comp π K hf, ← Measure.map_comp π L hf] at hm
  exact (renyiDivergence_map_likelihood a P Q hac) ▸ hm

variable {A : Type*} [MeasurableSpace A]

/-- Common-context mixing transfers a uniform ordered-pair bound to the output family. -/
theorem averagedKernel_renyi_le
    (K : Kernel (A × T) Y) [IsMarkovKernel K] (π : Measure T) [IsProbabilityMeasure π]
    (a : RenyiOrder) (c : ℝ)
    (h : ∀ u v t, renyiDivergence a (K (u, t)) (K (v, t)) ≤ (c : EReal)) (u v : A) :
    renyiDivergence a (averagedKernel K π u) (averagedKernel K π v) ≤ (c : EReal) := by
  rw [averagedKernel_apply, averagedKernel_apply]
  exact renyiDivergence_mixture_le a π _ _ c (h u v)
end FormalDP
end

end

section

/-! Arbitrary finite adaptive composition in `lem:gauss-composition`, with heterogeneous
output spaces and privacy uniform over every full history. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace FormalDP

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

/-- Zero releases use zero privacy budget. -/
theorem runAdaptive_zero_isZCDP (A : AdaptiveStages (X := X) (n := n) Z 0)
    [hmarkov : ∀ j, IsMarkovKernel (A j)] : IsZCDP (runAdaptive Z 0 A) 0 := by
  intro S T hST a
  change renyiDivergence a (Measure.dirac PUnit.unit) (Measure.dirac PUnit.unit) ≤ _
  simp [renyiDivergence_self]

/-- Finite adaptive composition with exactly the sum of the per-stage budgets. -/
theorem runAdaptive_isZCDP [∀ j, MeasurableSpace.CountablyGenerated (Z j)]
    (k : ℕ) (A : AdaptiveStages (X := X) (n := n) Z k) [hmarkov : ∀ j, IsMarkovKernel (A j)]
    (ρ : Fin k → ℝ)
    (hA : ∀ j, ∀ h : AdaptiveHistory Z j.val, IsZCDP (mechanismAtHistory (A j) h) (ρ j)) :
    IsZCDP (runAdaptive Z k A) (∑ j, ρ j) := by
  induction k with
  | zero => simpa using runAdaptive_zero_isZCDP Z A
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    exact @isZCDP_adaptiveMechanism X (AdaptiveHistory Z k) (Z k) _ _ _ n inferInstance
      (runAdaptive Z k (fun j => A j.castSucc) (_hmarkov := fun j => hmarkov j.castSucc)) (A (Fin.last k)) (hmarkov (Fin.last k))
      (∑ j : Fin k, ρ j.castSucc) (ρ (Fin.last k))
      (ih (fun j => A j.castSucc) (hmarkov := fun j => hmarkov j.castSucc) (fun j => ρ j.castSucc) (fun j => hA j.castSucc))
      (hA (Fin.last k))

/-- A final measurable readout of the transcript preserves the total budget. -/
theorem runAdaptive_postprocess_isZCDP [∀ j, MeasurableSpace.CountablyGenerated (Z j)]
    (k : ℕ) (A : AdaptiveStages (X := X) (n := n) Z k) [hmarkov : ∀ j, IsMarkovKernel (A j)]
    (ρ : Fin k → ℝ)
    (hA : ∀ j, ∀ h : AdaptiveHistory Z j.val, IsZCDP (mechanismAtHistory (A j) h) (ρ j))
    {Y : Type*} [MeasurableSpace Y] (f : AdaptiveHistory Z k → Y) (hf : Measurable f) :
    IsZCDP ((runAdaptive Z k A).postprocess f hf) (∑ j, ρ j) :=
  (runAdaptive_isZCDP Z k A ρ hA).postprocess _ f hf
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

/-- The manuscript's standard Borel output hypothesis supplies the countable-generation interface. -/
theorem runAdaptive_isZCDP_standardBorel [∀ j, StandardBorelSpace (Z j)]
    (k : ℕ) (A : AdaptiveStages (X := X) (n := n) Z k) [hmarkov : ∀ j, IsMarkovKernel (A j)]
    (ρ : Fin k → ℝ)
    (hA : ∀ j, ∀ h : AdaptiveHistory Z j.val, IsZCDP (mechanismAtHistory (A j) h) (ρ j)) :
    IsZCDP (runAdaptive Z k A) (∑ j, ρ j) :=
  runAdaptive_isZCDP Z k A ρ hA
end FormalDP
end

end

section

/-! Record subsampling and measurable selection of a countable family of
mechanisms. These interfaces construct the actual adaptive second-stage kernel. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace FormalDP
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

theorem IsZCDP.restrictRecords (M : Mechanism X Y m) {ρ : ℝ}
    (hM : IsZCDP M ρ) (hρ : 0 ≤ ρ) (e : Fin m ↪ Fin n) :
    IsZCDP (M.restrictRecords e) ρ := by
  intro S T hST a
  exact (isZCDP_iff_atMostOneChange M ρ hρ).mp hM _ _
    (adjacent_restrictRecords hST e) a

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

/-- Adaptive selection spends the sum of the two budgets, uniformly over every
possible first-stage output. Both releases are retained in this transcript. -/
theorem selectedMechanism_isZCDP [Countable ι] [MeasurableSingletonClass ι]
    [MeasurableSpace.CountableOrCountablyGenerated Z Y]
    (M₀ : Mechanism X Z n) (M : ι → Mechanism X Y n)
    (j : Z → ι) (hj : Measurable j) {ρ₀ ρ₁ : ℝ}
    (h₀ : IsZCDP M₀ ρ₀) (h₁ : ∀ i, IsZCDP (M i) ρ₁) :
    IsZCDP (adaptiveMechanism M₀ (selectedMechanismKernel M j hj)) (ρ₀ + ρ₁) := by
  apply isZCDP_adaptiveMechanism _ _ _ _ h₀
  intro z S T hST a
  rw [selectedMechanismKernel_atHistory]
  exact h₁ (j z) S T hST a
end FormalDP
end

end
