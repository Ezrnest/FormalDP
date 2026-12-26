import FormalDP.Probability.UniformPMF
import FormalDP.PrivateStatistics.ExperimentReduction
import FormalDP.Privacy.ApproximateDP

/-!
# PrivateStatistics / approximate-DP experiment reductions

The reductions in `ExperimentReduction` are privacy agnostic.  This file
connects their common-mixture constructions to the event-wise
`(ε, δ)`-DP interface, without reusing any Rényi or zCDP statement.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP

variable {I Z : Type*} [MeasurableSpace I] [MeasurableSpace Z]

/-! A probability mixture pays the additive defect only once. -/

theorem lintegral_approxDP_le (π : Measure I) [IsProbabilityMeasure π]
    (u v : I → ℝ≥0∞) (hv : Measurable v)
    (c d : ℝ≥0∞) (h : ∀ i, u i ≤ c * v i + d) :
    (∫⁻ i, u i ∂π) ≤ c * (∫⁻ i, v i ∂π) + d := by
  calc
    (∫⁻ i, u i ∂π) ≤ ∫⁻ i, c * v i + d ∂π :=
      lintegral_mono fun i => h i
    _ = c * (∫⁻ i, v i ∂π) + d := by
      rw [lintegral_add_left (hv.const_mul c) (fun _ => d),
        lintegral_const_mul c hv, lintegral_const]
      simp

section FrozenCell

variable {C X Y : Type*} [Fintype C] [MeasurableSpace C]
  [MeasurableSingletonClass C] [MeasurableSpace X] [MeasurableSpace Y]
  {n : ℕ}

/-! The frozen conditional experiment uses a common table of cell draws.
The two table maps differ in at most one original record, so an event-wise
DP bound can be integrated over that common table law. -/

theorem Mechanism.frozenCell_isApproxDP
    (M : Mechanism X Y n) (R : C → Measure X)
    [∀ c, IsProbabilityMeasure (R c)] {ε δ : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hM : IsApproxDP M ε δ) :
    IsApproxDP (M.frozenCell R) ε δ := by
  intro c e hce A hA
  have hm (c : Dataset C n) :
      (M.frozenCell R).kernel c =
        M.kernel.comap (fun t : Dataset (C → X) n => fun i => t i (c i))
          (by fun_prop) ∘ₘ iidLaw (Measure.pi R) n := by
    rw [M.frozenCell_apply, ← cellDataset_table_map R c]
    ext B hB
    rw [Measure.bind_apply hB M.kernel.aemeasurable,
      Measure.bind_apply hB (Kernel.aemeasurable _),
      lintegral_map (M.kernel.measurable_coe hB) (by fun_prop)]
    rfl
  rw [hm c, hm e]
  rw [Measure.bind_apply hA (Kernel.aemeasurable _),
    Measure.bind_apply hA (Kernel.aemeasurable _)]
  have hme : Measurable (fun t : Dataset (C → X) n => fun i => t i (e i)) := by
    fun_prop
  apply lintegral_approxDP_le (iidLaw (Measure.pi R) n)
    (fun t => M.kernel (fun i => t i (c i)) A)
    (fun t => M.kernel (fun i => t i (e i)) A)
    ((M.kernel.measurable_coe hA).comp hme)
    (approxDPFactor ε) (approxDPDefect δ)
  intro t
  exact (isApproxDP_iff_atMostOneChange M hε hδ).mp hM _ _
    (frozenCell_table_atMostOne hce t) A hA

/-- A positive-mass finite partition transfers an event-wise DP mechanism to
the frozen cell experiment, while preserving the center iid output law. -/

theorem Mechanism.exists_frozenPartition_isApproxDP
    (M : Mechanism X Y n) (P : Measure X) [IsProbabilityMeasure P]
    (f : X → C) (hf : Measurable f) (hpos : ∀ c, P (f ⁻¹' {c}) ≠ 0)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hM : IsApproxDP M ε δ) :
    ∃ N : Mechanism C Y n, IsApproxDP N ε δ ∧
      N.kernel ∘ₘ iidLaw (P.map f) n = M.kernel ∘ₘ iidLaw P n ∧
      ∀ c, N.kernel c = M.kernel ∘ₘ Measure.pi (fun i => P[|f ⁻¹' {c i}]) := by
  letI (c : C) : IsProbabilityMeasure P[|f ⁻¹' {c}] :=
    cond_isProbabilityMeasure (hpos c)
  letI : IsProbabilityMeasure (P.map f) := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  refine ⟨M.frozenCell (fun c => P[|f ⁻¹' {c}]),
    M.frozenCell_isApproxDP _ hε hδ hM, ?_, ?_⟩
  · exact M.frozenCell_iidLaw _ _ P (cellKernel_conditional_mix P f hf)
  · intro c
    exact M.frozenCell_apply _ c

end FrozenCell

section Symmetrization

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [Fintype X] [MeasurableSingletonClass X] {n : ℕ}

local instance : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
local instance : MeasurableSingletonClass (Equiv.Perm (Fin n)) := ⟨fun _ => trivial⟩

/-! Uniform random permutation is a common probability mixture. -/

theorem Mechanism.symmetrize_isApproxDP
    (M : Mechanism X Y n) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hM : IsApproxDP M ε δ) :
    IsApproxDP M.symmetrize ε δ := by
  intro S T hST A hA
  rw [M.symmetrize_event S hA, M.symmetrize_event T hA]
  let π : Measure (Equiv.Perm (Fin n)) := (uniformOfFintype _).toMeasure
  letI : IsProbabilityMeasure π := by
    dsimp [π]
    infer_instance
  let u : Equiv.Perm (Fin n) → ℝ≥0∞ := fun σ => M.kernel (S ∘ σ) A
  let v : Equiv.Perm (Fin n) → ℝ≥0∞ := fun σ => M.kernel (T ∘ σ) A
  have hv : Measurable v := by fun_prop
  have hm := lintegral_approxDP_le π u v hv
    (approxDPFactor ε) (approxDPDefect δ) (fun σ =>
      (isApproxDP_iff_atMostOneChange M hε hδ).mp hM _ _
        ((atMostOneChange_iff _ _).mpr (Or.inr (hST.permute σ))) A hA)
  change (∫⁻ σ, u σ ∂π) ≤ approxDPFactor ε * (∫⁻ σ, v σ ∂π) +
    approxDPDefect δ at hm
  simp only [lintegral_fintype] at hm
  simpa [π, u, v, uniformOfFintype_apply] using hm

/-! The count channel inherits the same event-wise DP inequality on every
attainable pair of neighboring count profiles. -/

theorem Mechanism.countChannel_isApproxDP
    (M : Mechanism X Y n) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hM : IsApproxDP M ε δ) :
    ∀ c c', CountAdjacent c c' → ∀ A : Set Y, MeasurableSet A →
      M.countChannel c A ≤ approxDPFactor ε * M.countChannel c' A +
        approxDPDefect δ := by
  intro c c' hcc A hA
  obtain ⟨S, T, hST, rfl, rfl⟩ := hcc
  rw [M.countChannel_factor, M.countChannel_factor]
  exact M.symmetrize_isApproxDP hε hδ hM S T hST A hA

/-- The finite-alphabet reduction packages the private symmetrized mechanism
and its parameter-independent count channel with the event-wise DP budget. -/

theorem Mechanism.exists_private_countChannel_isApproxDP
    (M : Mechanism X Y n) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hM : IsApproxDP M ε δ) :
    ∃ (N : Mechanism X Y n) (Q : Kernel (DatasetCountProfile X n) Y),
      IsApproxDP N ε δ ∧ IsMarkovKernel Q ∧
      (∀ S, Q (datasetCountProfile S) = N.kernel S) ∧
      (∀ (P : Measure X) [IsProbabilityMeasure P],
        N.kernel ∘ₘ iidLaw P n = M.kernel ∘ₘ iidLaw P n) ∧
      (∀ c c', CountAdjacent c c' → ∀ A : Set Y, MeasurableSet A →
        Q c A ≤ approxDPFactor ε * Q c' A + approxDPDefect δ) := by
  refine ⟨M.symmetrize, M.countChannel, M.symmetrize_isApproxDP hε hδ hM,
    inferInstance, M.countChannel_factor, M.symmetrize_iidLaw, ?_⟩
  exact M.countChannel_isApproxDP hε hδ hM

end Symmetrization

end FormalDP
