import FormalDP.LinearAlgebra.KyFan
import FormalDP.LinearAlgebra.MeasurableAllocation
import FormalDP.LinearAlgebra.Variational
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Measurable maximization of the fractional spectral objective

The least squared Frobenius norm breaks ties uniquely on a compact convex
face. Its graph is Borel by compact projection of the competing choices.
This avoids any regularity assumption on a choice of ordered eigenbases.
-/

noncomputable section
open MeasureTheory
open scoped Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
variable {p : ℕ} {t : ℝ}
local notation "Mat" => Matrix (Fin p) (Fin p) ℝ

theorem spectralAllocations_isClosed (P : Mat) (t : ℝ) :
    IsClosed (spectralAllocations P t) :=
  matrix_posSemidef_isClosed.inter
    ((matrix_posSemidef_isClosed.preimage (continuous_const.sub continuous_id)).inter
      (isClosed_le continuous_id.matrix_trace continuous_const))

theorem spectralAllocations_isCompact (P : Mat) (t : ℝ) :
    IsCompact (spectralAllocations P t) := by
  apply (isCompact_closedBall (0 : Mat) ‖P‖).of_isClosed_subset
    (spectralAllocations_isClosed P t)
  intro B hB
  rw [Metric.mem_closedBall, dist_zero_right]
  exact posSemidef_norm_le_of_difference hB.1 hB.2.1

theorem spectralAllocations_convex (P : Mat) (t : ℝ) : Convex ℝ (spectralAllocations P t) := by
  rintro A ⟨hl, hu, ht⟩ B ⟨hl', hu', ht'⟩ a b ha hb he
  refine ⟨(hl.smul ha).add (hl'.smul hb), ?_, ?_⟩
  · have h := (hu.smul ha).add (hu'.smul hb)
    rwa [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, he, one_smul] at h
  · rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    exact (add_le_add (mul_le_mul_of_nonneg_left ht ha)
      (mul_le_mul_of_nonneg_left ht' hb)).trans_eq (by rw [← add_mul, he, one_mul])

private def energy (B : Mat) : ℝ := ∑ i, ∑ j, B i j ^ 2

private theorem energy_continuous : Continuous (energy (p := p)) := by
  unfold energy
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ((continuous_apply j).comp (continuous_apply i)).pow 2

private theorem energy_strict {A B : Mat} (h : A ≠ B) :
    2 * energy ((1/2 : ℝ) • A + (1/2 : ℝ) • B) < energy A + energy B := by
  have h₀ (a b : ℝ) : 2 * (1 / 2 * a + 1 / 2 * b) ^ 2 ≤ a ^ 2 + b ^ 2 := by
    nlinarith [sq_nonneg (a - b)]
  have he : ∃ i j, A i j ≠ B i j := by
    by_contra! h'
    exact h (Matrix.ext h')
  obtain ⟨i, j, hij⟩ := he
  simp only [energy, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun a _ => Finset.sum_le_sum (fun b _ => h₀ _ _))
    ⟨i, Finset.mem_univ _, Finset.sum_lt_sum (fun b _ => h₀ _ _) ⟨j, Finset.mem_univ _, ?_⟩⟩
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hij)]

private def maximalGraph (K : Set Mat) :=
  {z : Mat × Mat | z.2 ∈ K ∧ ∀ B ∈ K, Matrix.trace (B * z.1) ≤ Matrix.trace (z.2 * z.1)}

private theorem maximalGraph_closed {K : Set Mat} (hk : IsCompact K) :
    IsClosed (maximalGraph K) := by
  simp only [maximalGraph, Set.setOf_and, Set.setOf_forall]
  refine (hk.isClosed.preimage continuous_snd).inter
    (isClosed_iInter fun B => isClosed_iInter fun _ => ?_)
  exact isClosed_le (continuous_const.mul continuous_fst).matrix_trace
    (continuous_snd.mul continuous_fst).matrix_trace

private def selectedGraph (K : Set Mat) :=
  {z : Mat × Mat | z ∈ maximalGraph K ∧ ∀ B, (z.1, B) ∈ maximalGraph K → energy z.2 ≤ energy B}

private theorem selectedGraph_exists {K : Set Mat} (hk : IsCompact K) (hn : K.Nonempty)
    (C : Mat) : ∃ B, (C, B) ∈ selectedGraph K := by
  obtain ⟨B, hb, ho⟩ := hk.exists_isMaxOn hn
    (f := fun B => Matrix.trace (B * C)) (continuous_id.mul continuous_const).matrix_trace.continuousOn
  have hc : IsCompact {A | (C, A) ∈ maximalGraph K} :=
    hk.of_isClosed_subset ((maximalGraph_closed hk).preimage
      (continuous_const.prodMk continuous_id)) (fun _ h => h.1)
  obtain ⟨A, ha, he⟩ := hc.exists_isMinOn ⟨B, hb, fun _ h => ho h⟩ energy_continuous.continuousOn
  exact ⟨A, ha, fun _ h => he h⟩

private theorem selectedGraph_injOn {K : Set Mat} (hk : Convex ℝ K) :
    Set.InjOn Prod.fst (selectedGraph K) := by
  rintro ⟨C,A⟩ ⟨⟨ha, ha'⟩, ea⟩ ⟨D,B⟩ ⟨⟨hb, hb'⟩, eb⟩ (he : C = D)
  subst D
  by_cases h : A = B
  · rw [h]
  let M := (1/2 : ℝ) • A + (1/2 : ℝ) • B
  have hm : (C, M) ∈ maximalGraph K := by
    refine ⟨hk ha hb (by norm_num) (by norm_num) (by norm_num), ?_⟩
    intro X hx
    change Matrix.trace (X * C) ≤ Matrix.trace (M * C)
    simp only [M, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    change ∀ X ∈ K, Matrix.trace (X * C) ≤ Matrix.trace (A * C) at ha'
    change ∀ X ∈ K, Matrix.trace (X * C) ≤ Matrix.trace (B * C) at hb'
    linarith [ha' X hx, hb' X hx]
  have h1 : energy A ≤ energy M := ea M hm
  have h2 : energy B ≤ energy M := eb M hm
  exact (not_lt.mpr (by rw [two_mul]; exact add_le_add h1 h2) (energy_strict h)).elim


private theorem selectedGraph_measurable [MeasurableSpace Mat] [BorelSpace Mat]
    {K : Set Mat} (hk : IsCompact K) : MeasurableSet (selectedGraph K) := by
  letI : PolishSpace Mat := inferInstanceAs (PolishSpace (Fin p → Fin p → ℝ))
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let bad (n : ℕ) := {w : (Mat × Mat) × K |
    (w.1.1, w.2.val) ∈ maximalGraph K ∧ energy w.2.val + 1 / (n + 1 : ℝ) ≤ energy w.1.2}
  have hc (n : ℕ) : IsClosed (bad n) :=
    ((maximalGraph_closed hk).preimage
      ((continuous_fst.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))).inter
      (isClosed_le ((energy_continuous.comp (continuous_subtype_val.comp continuous_snd)).add
        continuous_const) (energy_continuous.comp (continuous_snd.comp continuous_fst)))
  have he : selectedGraph K = maximalGraph K \ ⋃ n : ℕ, Prod.fst '' bad n := by
    ext z
    constructor
    · rintro ⟨hz, hu⟩
      refine ⟨hz, ?_⟩
      intro h
      obtain ⟨n, ⟨y, B⟩, ⟨hb, hl⟩, (rfl : y = z)⟩ := Set.mem_iUnion.mp h
      change energy B.val + 1 / (n + 1 : ℝ) ≤ energy y.2 at hl
      have hh := hu B hb
      exact (not_lt.mpr hl) (lt_add_of_le_of_pos hh (by positivity))
    · rintro ⟨hz, hu⟩
      refine ⟨hz, fun B hb => ?_⟩
      by_contra! h
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
      exact hu (Set.mem_iUnion.mpr ⟨n, (z, ⟨B, hb.1⟩), ⟨hb, by
        change energy B + 1 / (n + 1 : ℝ) ≤ energy z.2
        linarith⟩, rfl⟩)
  rw [he]
  exact (maximalGraph_closed hk).measurableSet.diff
    (MeasurableSet.iUnion fun n => (isClosedMap_fst_of_compactSpace _ (hc n)).measurableSet)

variable {Θ : Type*} [MeasurableSpace Θ] {C : Θ → Matrix (Fin p) (Fin p) ℝ}

/-- Measurable linear maximization over a fixed nonempty compact convex
matrix set. The objective field is allowed to be degenerate. -/
theorem exists_measurable_trace_maximizer (hm : StronglyMeasurable C)
    {K : Set Mat} (hk : IsCompact K) (hn : K.Nonempty) (hv : Convex ℝ K) :
    ∃ B : Θ → Matrix (Fin p) (Fin p) ℝ, StronglyMeasurable B ∧ ∀ θ, B θ ∈ K ∧
      ∀ A ∈ K, Matrix.trace (A * C θ) ≤ Matrix.trace (B θ * C θ) := by
  letI : MeasurableSpace Mat := borel Mat
  letI : BorelSpace Mat := ⟨rfl⟩
  letI : PolishSpace Mat := inferInstanceAs (PolishSpace (Fin p → Fin p → ℝ))
  choose B hB using fun θ => selectedGraph_exists hk hn (C θ)
  let g : Θ → selectedGraph K := fun θ => ⟨(C θ, B θ), hB θ⟩
  have he := ContinuousOn.measurableEmbedding (selectedGraph_measurable hk)
    continuous_fst.continuousOn (selectedGraph_injOn hv)
  have hg : Measurable g := he.measurable_comp_iff.mp hm.measurable
  exact ⟨B, (measurable_snd.comp (measurable_subtype_coe.comp hg)).stronglyMeasurable,
    fun θ => (hB θ).1⟩

/-- A measurable maximizer with varying projection and fixed budget. -/
theorem exists_measurable_spectralAllocation (ht : 0 ≤ t) (hC : ∀ θ, (C θ).PosSemidef)
    (hm : StronglyMeasurable C) {P : Θ → Mat} (hmP : StronglyMeasurable P)
    (hp : ∀ θ, (P θ).IsHermitian) (he : ∀ θ, P θ * P θ = P θ)
    (hs : ∀ θ, P θ * C θ * P θ = C θ) :
    ∃ B : Θ → Matrix (Fin p) (Fin p) ℝ, StronglyMeasurable B ∧ ∀ θ, B θ ∈ spectralAllocations (P θ) t ∧
      Matrix.trace (B θ * C θ) = fractionalKyFan t (hC θ) := by
  have hn : (spectralAllocations (1 : Mat) t).Nonempty :=
    ⟨0, Matrix.PosSemidef.zero, by rw [sub_zero]; exact Matrix.PosSemidef.one,
      by rwa [Matrix.trace_zero]⟩
  obtain ⟨A, ha, ho⟩ := exists_measurable_trace_maximizer hm
    (spectralAllocations_isCompact 1 t) hn (spectralAllocations_convex 1 t)
  refine ⟨fun θ => P θ * A θ * P θ, (hmP.mul ha).mul hmP, fun θ => ?_⟩
  obtain ⟨ha, hu⟩ := ho θ
  refine ⟨spectralAllocations_compress (hp θ) (he θ) ha, ?_⟩
  rw [Matrix.mul_assoc (P θ * A θ), Matrix.mul_assoc (P θ) (A θ),
    Matrix.trace_mul_comm (P θ), Matrix.mul_assoc, hs]
  apply le_antisymm (fractionalKyFan_optimal ht (hC θ) ha.1 ha.2.1 ha.2.2).1
  obtain ⟨B, hb, hv, hl, h⟩ := fractionalKyFan_exists ht (hC θ)
  exact h.symm.trans_le (hu B ⟨hb, hv, hl⟩)

end FormalDP
end
