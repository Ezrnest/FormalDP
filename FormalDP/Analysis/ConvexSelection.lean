import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Convergent choices from nested convex sets

A Hilbert space argument for attainment of finite-dimensional averages
of bounded measurable fields. Only integrable domination is needed for
passing to the limit in those averages.
-/
noncomputable section
open MeasureTheory Filter Topology
namespace FormalDP
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The sets need not be closed. The selected limit belongs to every closure. -/
theorem exists_tendsto_nested_convex {S : ℕ → Set H}
    (hn : ∀ n, (S n).Nonempty) (hs : Antitone S)
    (hc : ∀ n, Convex ℝ (S n)) {R : ℝ} (hb : ∀ u ∈ S 0, ‖u‖ ≤ R) :
    ∃ (u : ℕ → H) (v : H), (∀ n, u n ∈ S n) ∧ Tendsto u atTop (𝓝 v) := by
  let d := fun n => ⨅ w : S n, ‖(w : H)‖ ^ 2
  have hd (n) (w : H) (hw : w ∈ S n) : d n ≤ ‖w‖ ^ 2 :=
    ciInf_le (f := fun z : S n => ‖(z : H)‖ ^ 2)
      ⟨0, Set.forall_mem_range.mpr fun _ => sq_nonneg _⟩ ⟨w, hw⟩
  have hm : Monotone d := by
    intro n m h
    letI := (hn m).to_subtype
    exact le_ciInf fun w => hd n w (hs h w.property)
  have hu : BddAbove (Set.range d) := by
    refine ⟨R ^ 2, Set.forall_mem_range.mpr fun n => ?_⟩
    obtain ⟨u, h⟩ := hn n
    exact (hd n u h).trans (pow_le_pow_left₀ (norm_nonneg _) (hb u (hs (Nat.zero_le n) h)) 2)
  let D := ⨆ n, d n
  let e := fun n : ℕ => 1 / (n + 1 : ℝ)
  have hx (n : ℕ) : ∃ w ∈ S n, ‖w‖ ^ 2 < d n + e n := by
    letI := (hn n).to_subtype
    have hh : d n < d n + e n := lt_add_of_pos_right _ Nat.one_div_pos_of_nat
    obtain ⟨w, hw⟩ := exists_lt_of_ciInf_lt hh
    exact ⟨w, w.property, hw⟩
  choose u hmem hlt using hx
  have hy (n N : ℕ) (h : N ≤ n) : ‖u n‖ ^ 2 ≤ D + e N :=
    (hlt n).le.trans (add_le_add (le_ciSup hu n) (Nat.one_div_le_one_div h))
  have hC : CauchySeq u := by
    rw [cauchySeq_iff_le_tendsto_0]
    refine ⟨fun n => Real.sqrt (4 * (D + e n - d n)), fun _ => Real.sqrt_nonneg _, ?_, ?_⟩
    · intro n m N hn hm
      have hh := hd N _ (hc N (hs hn (hmem n)) (hs hm (hmem m))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
      rw [← smul_add, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)] at hh
      rw [dist_eq_norm]
      apply Real.le_sqrt_of_sq_le
      nlinarith [hy n N hn, hy m N hm, parallelogram_law_with_norm_mul ℝ (u n) (u m)]
    · have hlim : Tendsto d atTop (𝓝 D) := tendsto_atTop_ciSup hm hu
      have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using (((tendsto_const_nhds (x := D)).add he).sub hlim |>.const_mul 4).sqrt
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hC
  exact ⟨u, v, hmem, hv⟩

variable {Θ V : Type*} [MeasurableSpace Θ] [AddCommGroup V] [Module ℝ V]

/-- Select from successive convex constraints so that the bounded
observable converges almost everywhere, simultaneously in all coordinates.
No compactness of the parameter space is required. -/
theorem exists_ae_tendsto_nested_convex (μ : Measure Θ) [IsFiniteMeasure μ]
    {S : ℕ → Set V} (hn : ∀ n, (S n).Nonempty) (hs : Antitone S)
    (hc : ∀ n, Convex ℝ (S n)) (F : V → Θ → H)
    (ha : ∀ u v : V, ∀ a b : ℝ, ∀ θ, F (a • u + b • v) θ = a • F u θ + b • F v θ)
    (hm : ∀ u ∈ S 0, StronglyMeasurable (F u))
    {R : ℝ} (hR : 0 ≤ R) (hb : ∀ u ∈ S 0, ∀ θ, ‖F u θ‖ ≤ R) :
    ∃ (u : ℕ → V) (v : Θ → H), (∀ n, u n ∈ S n) ∧ StronglyMeasurable v ∧
      ∀ᵐ θ ∂μ, Tendsto (fun n => F (u n) θ) atTop (𝓝 (v θ)) := by
  let T := fun n => {x : Lp H 2 μ | ∃ u ∈ S n, x =ᵐ[μ] F u}
  have hne (n) : (T n).Nonempty := by
    obtain ⟨u, hu⟩ := hn n
    have h := hs (Nat.zero_le n) hu
    have hi : MemLp (F u) 2 μ := MemLp.of_bound
      (hm u h).aestronglyMeasurable R (Eventually.of_forall (hb u h))
    exact ⟨hi.toLp _, u, hu, hi.coeFn_toLp⟩
  have hsub : Antitone T := by
    rintro n m h x ⟨u, hu, he⟩
    exact ⟨u, hs h hu, he⟩
  have hv (n) : Convex ℝ (T n) := by
    rintro x ⟨u, hu, hx⟩ y ⟨v, hv, hy⟩ a b h₁ h₂ h₃
    refine ⟨a • u + b • v, hc n hu hv h₁ h₂ h₃, ?_⟩
    filter_upwards [Lp.coeFn_add (a • x) (b • y), Lp.coeFn_smul a x, Lp.coeFn_smul b y,
      hx, hy] with θ he ha' hb' hx' hy'
    simp only [he, Pi.add_apply, ha', hb', Pi.smul_apply, hx', hy', ha]
  have hbound : ∀ x ∈ T 0, ‖x‖ ≤ (measureUnivNNReal μ : ℝ) ^ (2 : ENNReal).toReal⁻¹ * R := by
    rintro x ⟨u, hu, hx⟩
    apply Lp.norm_le_of_ae_bound hR
    filter_upwards [hx] with θ hθ
    rw [hθ]
    exact hb u hu θ
  obtain ⟨x, y, hx, ht⟩ := exists_tendsto_nested_convex hne hsub hv hbound
  choose u hu he using hx
  obtain ⟨k, hk, hl⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  refine ⟨fun n => u (k n), y, fun n => hs (hk.id_le n) (hu _), Lp.stronglyMeasurable y, ?_⟩
  filter_upwards [ae_all_iff.mpr he, hl] with θ he' hl'
  apply hl'.congr'
  exact Eventually.of_forall fun n => he' (k n)

/-- Closedness of an affine image under dominated passage to the limit.
The observable can encode the decision in convenient Hilbert coordinates.
The output map is required to be affine only on feasible points. -/
theorem isClosed_affine_image_of_ae_tendsto
    (μ : Measure Θ) [IsFiniteMeasure μ] {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {K : Set V} (hk : Convex ℝ K)
    (F : V → Θ → H)
    (ha : ∀ u v : V, ∀ a b : ℝ, ∀ θ, F (a • u + b • v) θ = a • F u θ + b • F v θ)
    (hm : ∀ u ∈ K, StronglyMeasurable (F u))
    {R : ℝ} (hR : 0 ≤ R) (hb : ∀ u ∈ K, ∀ θ, ‖F u θ‖ ≤ R)
    (A : V → W)
    (hl : ∀ u ∈ K, ∀ v ∈ K, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      A (a • u + b • v) = a • A u + b • A v)
    (ht : ∀ (u : ℕ → V) (w : Θ → H), (∀ n, u n ∈ K) → StronglyMeasurable w →
      (∀ᵐ θ ∂μ, Tendsto (fun n => F (u n) θ) atTop (𝓝 (w θ))) →
      ∃ v ∈ K, Tendsto (fun n => A (u n)) atTop (𝓝 (A v))) :
    IsClosed (A '' K) := by
  apply isClosed_of_closure_subset
  intro z hz
  let e := fun n : ℕ => 1 / (n + 1 : ℝ)
  let S := fun n => {u | u ∈ K ∧ A u ∈ Metric.closedBall z (e n)}
  have hn (n) : (S n).Nonempty := by
    obtain ⟨_, ⟨u, hu, rfl⟩, h⟩ := Metric.mem_closure_iff.mp hz (e n) Nat.one_div_pos_of_nat
    exact ⟨u, hu, Metric.mem_closedBall.mpr ((dist_comm _ _).trans_le h.le)⟩
  have hs : Antitone S := by
    rintro n m h u ⟨hu, he⟩
    exact ⟨hu, Metric.closedBall_subset_closedBall (Nat.one_div_le_one_div h) he⟩
  have hc (n) : Convex ℝ (S n) := by
    rintro u ⟨hu, he⟩ v ⟨hv, he'⟩ a b h₁ h₂ h₃
    refine ⟨hk hu hv h₁ h₂ h₃, ?_⟩
    rw [hl u hu v hv a b h₁ h₂ h₃]
    exact convex_closedBall z (e n) he he' h₁ h₂ h₃
  obtain ⟨u, w, hu, hw, he⟩ := exists_ae_tendsto_nested_convex μ hn hs hc F ha
    (fun u h => hm u h.1) hR (fun u h => hb u h.1)
  obtain ⟨v, hv, hl'⟩ := ht u w (fun n => (hu n).1) hw he
  refine ⟨v, hv, tendsto_nhds_unique hl' ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun n => dist_nonneg) (fun n => Metric.mem_closedBall.mp (hu n).2)
    tendsto_one_div_add_atTop_nhds_zero_nat


end FormalDP
end
