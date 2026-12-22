import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.MetricSpace.HausdorffDistance
import FormalDP.Papers.PreciseEfficiency.Geometry.Diameter.Region
import FormalDP.Statistics.DensityModels.Score
import Mathlib.Topology.Maps.Proper.Basic
import FormalDP.LinearAlgebra.HilbertSchmidt
import Mathlib.Analysis.Convex.Integral
import Mathlib.Topology.MetricSpace.Sequences
import FormalDP.Papers.PreciseEfficiency.Geometry.Diameter.FisherBounds
import FormalDP.Papers.PreciseEfficiency.Geometry.MatrixInformation
import FormalDP.Papers.PreciseEfficiency.Geometry.Unified.Region
import FormalDP.Statistics.DensityModels.Differentiation
import FormalDP.LinearAlgebra.Variational
import FormalDP.Papers.PreciseEfficiency.Geometry.Unified.Representation

/-!
# Papers / PreciseEfficiency / Geometry / Stability / RegionContinuity

Hilbert–Schmidt matching controls perturbations of information regions and their quadratic forms.
-/

section

/-! A quantitative obstruction to approximating a two-point set by a convex set containing zero. -/
noncomputable section
namespace FormalDP
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem convex_hausdorff_pair_gap {S : Set H} (hS : Convex ℝ S) (h0 : (0 : H) ∈ S)
    (z : H) (hfin : Metric.hausdorffEDist S {0, z} ≠ ⊤) :
    ‖z‖ / 3 ≤ Metric.hausdorffDist S {0, z} := by
  by_contra! hh
  have hr : 0 < ‖z‖ / 3 := lt_of_le_of_lt Metric.hausdorffDist_nonneg hh
  obtain ⟨y, hy, hzy⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt'
    (Set.mem_insert_of_mem 0 (Set.mem_singleton z)) hh hfin
  have hm : (1 / 2 : ℝ) • y ∈ S := by
    simpa only [smul_zero, zero_add] using hS h0 hy
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  obtain ⟨w, hw, hmw⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hm hh hfin
  rcases Set.mem_insert_iff.mp hw with hw | hw
  · subst w
    have hny : ‖y‖ / 2 < ‖z‖ / 3 := by
      simpa [dist_zero_right, norm_smul, div_eq_mul_inv, mul_comm] using hmw
    have hn := norm_le_norm_sub_add z y
    have hd : ‖z - y‖ < ‖z‖ / 3 := by simpa only [dist_eq_norm, norm_sub_rev] using hzy
    linarith
  · have hw' := Set.mem_singleton_iff.mp hw
    subst w
    have he : z = (2 : ℝ) • (z - (1 / 2 : ℝ) • y) - (z - y) := by module
    have hn : ‖z‖ ≤ 2 * ‖z - (1 / 2 : ℝ) • y‖ + ‖z - y‖ := by
      calc
        ‖z‖ = ‖(2 : ℝ) • (z - (1 / 2 : ℝ) • y) - (z - y)‖ := congrArg norm he
        _ ≤ ‖(2 : ℝ) • (z - (1 / 2 : ℝ) • y)‖ + ‖z - y‖ := norm_sub_le _ _
        _ = _ := by norm_num [norm_smul]
    have hd : ‖z - y‖ < ‖z‖ / 3 := by simpa only [dist_eq_norm, norm_sub_rev] using hzy
    have hmz : ‖z - (1 / 2 : ℝ) • y‖ < ‖z‖ / 3 := by
      simpa only [dist_eq_norm, norm_sub_rev] using hmw
    linarith
end FormalDP
end

end

section

/-! Compact-target matching extends the uniform HS error to the full information region.
This is the closure step of `lem:score-density-stability`. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology NNReal
namespace FormalDP
variable {p : ℕ}

/-- A compact target makes the set of points with a bounded HS matching error closed. -/
theorem isClosed_hilbertSchmidt_matching (K : Set (E p →L[ℝ] E p))
    (hK : IsCompact K) (c : ℝ) :
    IsClosed {J | ∃ L ∈ K, hilbertSchmidtNorm (J - L) ≤ c} := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hc : IsClosed {z : (E p →L[ℝ] E p) × K |
      hilbertSchmidtNorm (z.1 - z.2.val) ≤ c} :=
    isClosed_le (continuous_hilbertSchmidtNorm.comp
      (continuous_fst.sub (continuous_subtype_val.comp continuous_snd))) continuous_const
  have hi := isClosedMap_fst_of_compactSpace _ hc
  convert hi using 1
  ext J
  simp only [Set.mem_setOf_eq, Set.mem_image, Prod.exists, Subtype.exists]
  aesop

variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- The matched point lies in the actual target region, even for source closure points. -/
theorem diameterInformationRegion_hilbertSchmidt_matching (s : Score μ p) (t : Score ν p)
    (c : ℝ) (hmatch : ∀ (d : ℕ) (Φ : UnitDiameterStatistic X (E d)),
      hilbertSchmidtNorm (gram (scoreOperator s Φ.toFun (Φ.memLp μ 2)) -
        gram (scoreOperator t Φ.toFun (Φ.memLp ν 2))) ≤ c)
    {J : E p →L[ℝ] E p} (hJ : J ∈ diameterInformationRegion s) :
    ∃ K ∈ diameterInformationRegion t, hilbertSchmidtNorm (J - K) ≤ c := by
  apply closure_minimal (t := {J | ∃ K ∈ diameterInformationRegion t,
    hilbertSchmidtNorm (J - K) ≤ c}) ?_
    (isClosed_hilbertSchmidt_matching _ (diameterInformationRegion_isCompact t) c) hJ
  rintro _ ⟨d, Φ, rfl⟩
  exact ⟨_, subset_closure ⟨d, Φ, rfl⟩, hmatch d Φ⟩

end FormalDP
end

end

section

/-! Average information near a compact convex target region.
Manuscript: the average-information step in `subsec:matrix-local-lower`.
Closed convex error neighborhoods give the exact HS bound without a measurable selection. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology NNReal
namespace FormalDP
variable {p : ℕ}

/-- A convex target has convex neighborhoods measured in the exact HS norm. -/
theorem convex_hilbertSchmidt_matching {S : Set (E p →L[ℝ] E p)} (hS : Convex ℝ S) (ε : ℝ) :
    Convex ℝ {J | ∃ K ∈ S, hilbertSchmidtNorm (J - K) ≤ ε} := by
  intro J hJ L hL a b ha hb hab
  obtain ⟨K, hK, hJK⟩ := hJ
  obtain ⟨M, hM, hLM⟩ := hL
  refine ⟨a • K + b • M, hS hK hM ha hb hab, ?_⟩
  have he : (a • J + b • L) - (a • K + b • M) = a • (J - K) + b • (L - M) := by module
  rw [he]
  calc
    _ ≤ hilbertSchmidtNorm (a • (J - K)) + hilbertSchmidtNorm (b • (L - M)) :=
      hilbertSchmidtNorm_add_le _ _
    _ = a * hilbertSchmidtNorm (J - K) + b * hilbertSchmidtNorm (L - M) := by
      rw [hilbertSchmidtNorm_smul, hilbertSchmidtNorm_smul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * ε + b * ε := add_le_add (mul_le_mul_of_nonneg_left hJK ha)
      (mul_le_mul_of_nonneg_left hLM hb)
    _ = ε := by rw [← add_mul, hab, one_mul]

/-- Compact targets give a closed graph for both the information point and error radius. -/
theorem isClosed_hilbertSchmidt_matching_graph (S : Set (E p →L[ℝ] E p)) (hS : IsCompact S) :
    IsClosed {z : (E p →L[ℝ] E p) × ℝ | ∃ K ∈ S, hilbertSchmidtNorm (z.1 - K) ≤ z.2} := by
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have hc : IsClosed {z : ((E p →L[ℝ] E p) × ℝ) × S |
      hilbertSchmidtNorm (z.1.1 - z.2.val) ≤ z.1.2} :=
    isClosed_le (continuous_hilbertSchmidtNorm.comp
      ((continuous_fst.comp continuous_fst).sub (continuous_subtype_val.comp continuous_snd)))
      (continuous_snd.comp continuous_fst)
  have hi := isClosedMap_fst_of_compactSpace _ hc
  convert! hi using 1
  ext z
  simp only [Set.mem_setOf_eq, Set.mem_image, Prod.exists, Subtype.exists]
  aesop

/-- HS error neighborhoods of a compact target are compact in the existing operator topology. -/
theorem isCompact_hilbertSchmidt_matching (S : Set (E p →L[ℝ] E p))
    (hS : IsCompact S) (ε : ℝ) :
    IsCompact {J | ∃ K ∈ S, hilbertSchmidtNorm (J - K) ≤ ε} := by
  apply Metric.isCompact_of_isClosed_isBounded (isClosed_hilbertSchmidt_matching S hS ε)
  obtain ⟨C, hC⟩ := hS.isBounded.exists_norm_le
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨(p : ℝ) * ε + C, ?_⟩
  rintro J ⟨K, hK, hJK⟩
  calc
    ‖J‖ ≤ ‖J - K‖ + ‖K‖ := norm_le_norm_sub_add _ _
    _ ≤ (p : ℝ) * ε + C := add_le_add
      ((opNorm_le_dim_mul_hilbertSchmidtNorm _).trans
        (mul_le_mul_of_nonneg_left hJK (Nat.cast_nonneg _))) (hC K hK)

/-- Integration preserves the full HS matching radius around a compact convex region. -/
theorem integral_hilbertSchmidt_matching {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {S : Set (E p →L[ℝ] E p)}
    (hS : IsCompact S) (hconv : Convex ℝ S) {J : Ω → E p →L[ℝ] E p}
    (hJ : Integrable J ν) {ε : ℝ}
    (hm : ∀ᵐ θ ∂ν, ∃ K ∈ S, hilbertSchmidtNorm (J θ - K) ≤ ε) :
    ∃ K ∈ S, hilbertSchmidtNorm ((∫ θ, J θ ∂ν) - K) ≤ ε :=
  (convex_hilbertSchmidt_matching hconv ε).integral_mem
    (isClosed_hilbertSchmidt_matching S hS ε) hm hJ

/-- Every limit of information points with vanishing HS error belongs to the target. -/
theorem mem_of_tendsto_hilbertSchmidt_matching {I : Type*} {l : Filter I} [l.NeBot]
    {S : Set (E p →L[ℝ] E p)} (hS : IsCompact S)
    {J : I → E p →L[ℝ] E p} {ε : I → ℝ} {K : E p →L[ℝ] E p}
    (hJ : Tendsto J l (𝓝 K)) (hε : Tendsto ε l (𝓝 0))
    (hm : ∀ᶠ i in l, ∃ L ∈ S, hilbertSchmidtNorm (J i - L) ≤ ε i) : K ∈ S := by
  have h := (isClosed_hilbertSchmidt_matching_graph S hS).mem_of_tendsto
    (hJ.prodMk_nhds hε) hm
  obtain ⟨L, hL, he⟩ := h
  have hz := (hilbertSchmidtNorm_eq_zero_iff _).mp
    (le_antisymm he (hilbertSchmidtNorm_nonneg _))
  have heq : K = L := sub_eq_zero.mp hz
  rw [heq]
  exact hL

/-- Arbitrarily small matching errors characterize membership in a compact target. -/
theorem mem_of_forall_hilbertSchmidt_matching {S : Set (E p →L[ℝ] E p)} (hS : IsCompact S)
    {J : E p →L[ℝ] E p}
    (hm : ∀ ε > 0, ∃ K ∈ S, hilbertSchmidtNorm (J - K) ≤ ε) : J ∈ S := by
  apply mem_of_tendsto_hilbertSchmidt_matching (l := 𝓝[Set.Ioi (0 : ℝ)] 0) hS
    tendsto_const_nhds nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact hm ε hε

/-- Measurability and a uniform HS matching bound already imply integrability. -/
theorem integrable_of_hilbertSchmidt_matching {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {S : Set (E p →L[ℝ] E p)}
    (hS : IsCompact S) {J : Ω → E p →L[ℝ] E p}
    (hJ : AEStronglyMeasurable J ν) {ε : ℝ}
    (hm : ∀ᵐ θ ∂ν, ∃ K ∈ S, hilbertSchmidtNorm (J θ - K) ≤ ε) : Integrable J ν := by
  obtain ⟨C, hC⟩ := (isCompact_hilbertSchmidt_matching S hS ε).isBounded.exists_norm_le
  apply (integrable_const C).mono' hJ
  filter_upwards [hm] with θ hθ
  exact hC _ hθ

/-- Convergent sequences with eventually arbitrarily small HS errors have limits in the target. -/
theorem mem_of_tendsto_eventually_hilbertSchmidt_matching {I : Type*} {l : Filter I} [l.NeBot]
    {S : Set (E p →L[ℝ] E p)} (hS : IsCompact S)
    {J : I → E p →L[ℝ] E p} {K : E p →L[ℝ] E p} (hJ : Tendsto J l (𝓝 K))
    (hm : ∀ ε > 0, ∀ᶠ i in l, ∃ L ∈ S, hilbertSchmidtNorm (J i - L) ≤ ε) : K ∈ S := by
  apply mem_of_forall_hilbertSchmidt_matching hS
  intro ε hε
  exact (isClosed_hilbertSchmidt_matching S hS ε).mem_of_tendsto hJ (hm ε hε)

/-- Vanishing matching errors provide boundedness, a convergent subsequence, and target membership. -/
theorem exists_subsequence_of_hilbertSchmidt_matching {S : Set (E p →L[ℝ] E p)}
    (hS : IsCompact S) (J : ℕ → E p →L[ℝ] E p)
    (hm : ∀ ε > 0, ∀ᶠ n in atTop, ∃ K ∈ S, hilbertSchmidtNorm (J n - K) ≤ ε) :
    ∃ K ∈ S, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (J ∘ φ) atTop (𝓝 K) := by
  obtain ⟨K, _, φ, hφ, ht⟩ := ((isCompact_hilbertSchmidt_matching S hS 1).isSeqCompact).subseq_of_frequently_in (hm 1 (by norm_num)).frequently
  refine ⟨K, ?_, φ, hφ, ht⟩
  apply mem_of_tendsto_eventually_hilbertSchmidt_matching hS ht
  intro ε hε
  exact hφ.tendsto_atTop.eventually (hm ε hε)
end FormalDP
end

end

section

/-! Nonnegative supremum--infimum HS errors for `lem:score-density-stability`.
Extended values avoid assigning arbitrary real suprema to unbounded sets. -/
noncomputable section
open Filter
open scoped ENNReal Topology
namespace FormalDP
variable {p : ℕ}

/-- Distance to an information set, with the infimum over actual members. -/
def informationHSError (J : E p →L[ℝ] E p) (S : Set (E p →L[ℝ] E p)) : ℝ≥0∞ :=
  ⨅ K : S, ENNReal.ofReal (hilbertSchmidtNorm (J - K.val))

theorem informationHSError_le {J K : E p →L[ℝ] E p}
    {S : Set (E p →L[ℝ] E p)} (hK : K ∈ S) :
    informationHSError J S ≤ ENNReal.ofReal (hilbertSchmidtNorm (J - K)) :=
  iInf_le (fun L : S => ENNReal.ofReal (hilbertSchmidtNorm (J - L.val))) ⟨K, hK⟩

variable {T : Type*} [PseudoMetricSpace T]

/-- Worst directed information error over a closed parameter ball and the full source set. -/
def localInformationError (R : T → Set (E p →L[ℝ] E p)) (θ₀ : T) (η : ℝ) : ℝ≥0∞ :=
  ⨆ θ, ⨆ (_ : dist θ θ₀ ≤ η), ⨆ J : R θ, informationHSError J.val (R θ₀)

theorem localInformationError_le (R : T → Set (E p →L[ℝ] E p)) (θ₀ : T)
    {η c : ℝ} (hm : ∀ θ, dist θ θ₀ ≤ η → ∀ J ∈ R θ,
      ∃ K ∈ R θ₀, hilbertSchmidtNorm (J - K) ≤ c) :
    localInformationError R θ₀ η ≤ ENNReal.ofReal c := by
  apply iSup_le
  intro θ
  apply iSup_le
  intro hθ
  apply iSup_le
  intro J
  obtain ⟨K, hK, hbound⟩ := hm θ hθ J.val J.property
  exact (informationHSError_le hK).trans (ENNReal.ofReal_le_ofReal hbound)

theorem localInformationError_mono (R : T → Set (E p →L[ℝ] E p)) (θ₀ : T) :
    Monotone (localInformationError R θ₀) := by
  intro a b hab
  apply iSup_le
  intro θ
  apply iSup_le
  intro hθ
  exact le_iSup_of_le θ (le_iSup_of_le (hθ.trans hab) le_rfl)

/-- Uniform closed-ball matching proves the actual supremum--infimum limit. -/
theorem localInformationError_tendsto_zero (R : T → Set (E p →L[ℝ] E p)) (θ₀ : T)
    (hm : ∀ ε > 0, ∃ δ > 0, ∀ θ, dist θ θ₀ ≤ δ → ∀ J ∈ R θ,
      ∃ K ∈ R θ₀, hilbertSchmidtNorm (J - K) < ε) :
    Tendsto (localInformationError R θ₀) (𝓝 0) (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  obtain ⟨r, _, hr, hre⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  obtain ⟨δ, hδ, hmatch⟩ := hm r (ENNReal.ofReal_pos.mp hr)
  filter_upwards [eventually_lt_nhds hδ] with η hη
  apply le_trans (localInformationError_le R θ₀ ?_) hre.le
  intro θ hθ J hJ
  obtain ⟨K, hK, hk⟩ := hmatch θ (hθ.trans hη.le) J hJ
  exact ⟨K, hK, hk.le⟩

/-- The error is finite near zero; the real limit cannot conceal infinite errors. -/
theorem localInformationError_eventually_finite (R : T → Set (E p →L[ℝ] E p)) (θ₀ : T)
    (ht : Tendsto (localInformationError R θ₀) (𝓝 0) (𝓝 0)) :
    ∀ᶠ η in 𝓝 (0 : ℝ), localInformationError R θ₀ η < ∞ :=
  ht.eventually (eventually_lt_nhds ENNReal.zero_lt_top)

theorem localInformationError_toReal_tendsto_zero (R : T → Set (E p →L[ℝ] E p)) (θ₀ : T)
    (ht : Tendsto (localInformationError R θ₀) (𝓝 0) (𝓝 0)) :
    Tendsto (fun η => (localInformationError R θ₀ η).toReal) (𝓝 0) (𝓝 0) := by
  simpa only [Function.comp_def, ENNReal.toReal_zero] using
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ht
end FormalDP
end

end

section

/-! Local boundedness of Gamma in `lem:score-density-stability`. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology NNReal ENNReal
namespace FormalDP
variable {X T : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ}

theorem density_informationCoefficient_le (f : X → ℝ≥0) (hf : AEMeasurable f μ)
    [IsProbabilityMeasure (μ.withDensity fun x => f x)]
    (s : Score (μ.withDensity fun x => f x) p) (x₀ : X) :
    informationCoefficient s ≤ ENNReal.ofReal
      ((Real.sqrt p * (∫ x, ‖densityWeightedScore f s x‖ ∂μ)) ^ 2) := by
  apply informationCoefficient_le
  intro d Φ
  rw [scoreOperator_eq_anchored_density f hf s Φ x₀]
  exact pow_le_pow_left₀ (hilbertSchmidtNorm_nonneg _)
    (densityScoreOperator_hilbertSchmidtNorm_le _ _ _ _) 2

theorem density_informationCoefficient_finite (f : X → ℝ≥0) (hf : AEMeasurable f μ)
    [IsProbabilityMeasure (μ.withDensity fun x => f x)]
    (s : Score (μ.withDensity fun x => f x) p) (x₀ : X) :
    informationCoefficient s < ∞ :=
  (density_informationCoefficient_le f hf s x₀).trans_lt ENNReal.ofReal_lt_top

variable [TopologicalSpace T] (f : T → X → ℝ≥0) (hf : ∀ θ, AEMeasurable (f θ) μ)
  [∀ θ, IsProbabilityMeasure (μ.withDensity fun x => f θ x)]
  (s : ∀ θ, Score (μ.withDensity fun x => f θ x) p) {θ₀ : T}

/-- One finite constant bounds Gamma throughout a parameter neighborhood. -/
theorem density_informationCoefficient_locally_bounded
    (hc : ContinuousAt (fun θ => (densityWeightedScore_integrable (f θ) (hf θ) (s θ)).toL1
      (densityWeightedScore (f θ) (s θ))) θ₀) (x₀ : X) :
    ∀ᶠ θ in 𝓝 θ₀, informationCoefficient (s θ) ≤ ENNReal.ofReal
      ((Real.sqrt p * ((∫ x, ‖densityWeightedScore (f θ₀) (s θ₀) x‖ ∂μ) + 1)) ^ 2) := by
  filter_upwards [densityL1_eventually_mass_le
    (fun θ => densityWeightedScore (f θ) (s θ))
    (fun θ => densityWeightedScore_integrable (f θ) (hf θ) (s θ)) hc] with θ hθ
  apply (density_informationCoefficient_le (f θ) (hf θ) (s θ) x₀).trans
  apply ENNReal.ofReal_le_ofReal
  apply pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (integral_nonneg fun _ => norm_nonneg _))
  exact mul_le_mul_of_nonneg_left hθ (Real.sqrt_nonneg _)

/-- Real Gamma has the same explicit local bound. -/
theorem density_informationCoefficient_real_locally_bounded
    (hc : ContinuousAt (fun θ => (densityWeightedScore_integrable (f θ) (hf θ) (s θ)).toL1
      (densityWeightedScore (f θ) (s θ))) θ₀) (x₀ : X) :
    ∀ᶠ θ in 𝓝 θ₀, (informationCoefficient (s θ)).toReal ≤
      (Real.sqrt p * ((∫ x, ‖densityWeightedScore (f θ₀) (s θ₀) x‖ ∂μ) + 1)) ^ 2 := by
  filter_upwards [density_informationCoefficient_locally_bounded f hf s hc x₀] with θ hθ
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hθ).trans_eq
    (ENNReal.toReal_ofReal (sq_nonneg _))

/-- Local boundedness stated directly for the original real Gamma definition. -/
theorem density_traceInformationEnvelope_locally_bounded
    (hc : ContinuousAt (fun θ => (densityWeightedScore_integrable (f θ) (hf θ) (s θ)).toL1
      (densityWeightedScore (f θ) (s θ))) θ₀) (x₀ : X) :
    ∀ᶠ θ in 𝓝 θ₀, traceInformationEnvelope (s θ) ≤
      (Real.sqrt p * ((∫ x, ‖densityWeightedScore (f θ₀) (s θ₀) x‖ ∂μ) + 1)) ^ 2 := by
  simpa only [informationCoefficient_toReal_eq_traceEnvelope] using
    density_informationCoefficient_real_locally_bounded f hf s hc x₀
end FormalDP
end

end

section

/-! Parameter-dependent information regions under a common dominating measure.
`lem:score-density-stability`: full-region matching, before the shrinking-ball supremum. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology NNReal
namespace FormalDP
variable {X T : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ}

theorem density_diameterInformationRegion_hilbertSchmidt_matching (f k : X → ℝ≥0)
    (hf : AEMeasurable f μ) (hk : AEMeasurable k μ)
    [IsProbabilityMeasure (μ.withDensity fun x => f x)]
    [IsProbabilityMeasure (μ.withDensity fun x => k x)]
    (s : Score (μ.withDensity fun x => f x) p)
    (t : Score (μ.withDensity fun x => k x) p) (x₀ : X)
    {J : E p →L[ℝ] E p} (hJ : J ∈ diameterInformationRegion s) :
    ∃ K ∈ diameterInformationRegion t, hilbertSchmidtNorm (J - K) ≤
      Real.sqrt p * (((∫ x, ‖densityWeightedScore f s x‖ ∂μ) +
        ∫ x, ‖densityWeightedScore k t x‖ ∂μ) *
        (∫ x, ‖densityWeightedScore f s x - densityWeightedScore k t x‖ ∂μ)) :=
  diameterInformationRegion_hilbertSchmidt_matching s t _
    (fun _ Φ => scoreOperator_density_gram_hilbertSchmidtNorm_le f k hf hk s t Φ x₀) hJ

section Topological
variable [TopologicalSpace T] (f : T → X → ℝ≥0) (hf : ∀ θ, AEMeasurable (f θ) μ)
  [∀ θ, IsProbabilityMeasure (μ.withDensity fun x => f θ x)]
  (s : ∀ θ, Score (μ.withDensity fun x => f θ x) p) {θ₀ : T}

/-- A single neighborhood controls every point of the entire source information region. -/
theorem density_diameterInformationRegion_eventually_matching
    (hc : ContinuousAt (fun θ => (densityWeightedScore_integrable (f θ) (hf θ) (s θ)).toL1
      (densityWeightedScore (f θ) (s θ))) θ₀) (x₀ : X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ θ in 𝓝 θ₀, ∀ J ∈ diameterInformationRegion (s θ),
      ∃ K ∈ diameterInformationRegion (s θ₀), hilbertSchmidtNorm (J - K) < ε := by
  have he := densityL1_gram_error_tendsto_zero
    (fun θ => densityWeightedScore (f θ) (s θ))
    (fun θ => densityWeightedScore_integrable (f θ) (hf θ) (s θ)) hc
  filter_upwards [he.eventually (eventually_lt_nhds hε)] with θ hθ
  intro J hJ
  obtain ⟨K, hK, hbound⟩ := density_diameterInformationRegion_hilbertSchmidt_matching
    (f θ) (f θ₀) (hf θ) (hf θ₀) (s θ) (s θ₀) x₀ hJ
  exact ⟨K, hK, hbound.trans_lt hθ⟩
end Topological

section Metric
variable [PseudoMetricSpace T] (f : T → X → ℝ≥0) (hf : ∀ θ, AEMeasurable (f θ) μ)
  [∀ θ, IsProbabilityMeasure (μ.withDensity fun x => f θ x)]
  (s : ∀ θ, Score (μ.withDensity fun x => f θ x) p) {θ₀ : T}

/-- Closed parameter balls, including their boundaries, admit a uniform matching radius. -/
theorem density_diameterInformationRegion_closedBall_matching
    (hc : ContinuousAt (fun θ => (densityWeightedScore_integrable (f θ) (hf θ) (s θ)).toL1
      (densityWeightedScore (f θ) (s θ))) θ₀) (x₀ : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ θ, dist θ θ₀ ≤ δ → ∀ J ∈ diameterInformationRegion (s θ),
      ∃ K ∈ diameterInformationRegion (s θ₀), hilbertSchmidtNorm (J - K) < ε := by
  obtain ⟨r, hr, hmatch⟩ := Metric.eventually_nhds_iff.mp
    (density_diameterInformationRegion_eventually_matching f hf s hc x₀ hε)
  refine ⟨r / 2, half_pos hr, fun θ hθ => hmatch ?_⟩
  exact hθ.trans_lt (half_lt_self hr)
end Metric
end FormalDP
end

end

section

/-! The supremum--infimum conclusion of `lem:score-density-stability`, under the
explicit L1-continuous density-score interface. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology NNReal ENNReal
namespace FormalDP
variable {X T : Type*} [MeasurableSpace X] [PseudoMetricSpace T]
  {μ : Measure X} {p : ℕ}
  (f : T → X → ℝ≥0) (hf : ∀ θ, AEMeasurable (f θ) μ)
  [∀ θ, IsProbabilityMeasure (μ.withDensity fun x => f θ x)]
  (s : ∀ θ, Score (μ.withDensity fun x => f θ x) p) {θ₀ : T}

theorem density_informationError_tendsto_zero
    (hc : ContinuousAt (fun θ => (densityWeightedScore_integrable (f θ) (hf θ) (s θ)).toL1
      (densityWeightedScore (f θ) (s θ))) θ₀) (x₀ : X) :
    Tendsto (localInformationError (fun θ => diameterInformationRegion (s θ)) θ₀)
      (𝓝 (0 : ℝ)) (𝓝 0) :=
  localInformationError_tendsto_zero _ θ₀
    (fun _ hε => density_diameterInformationRegion_closedBall_matching f hf s hc x₀ hε)

/-- This separate finiteness result prevents `toReal` from hiding infinite errors. -/
theorem density_informationError_eventually_finite
    (hc : ContinuousAt (fun θ => (densityWeightedScore_integrable (f θ) (hf θ) (s θ)).toL1
      (densityWeightedScore (f θ) (s θ))) θ₀) (x₀ : X) :
    ∀ᶠ η in 𝓝 (0 : ℝ),
      localInformationError (fun θ => diameterInformationRegion (s θ)) θ₀ η < ∞ :=
  localInformationError_eventually_finite _ θ₀
    (density_informationError_tendsto_zero f hf s hc x₀)

/-- Real-valued error tends to zero as the closed-ball radius decreases to zero. -/
theorem density_informationError_real_right_limit
    (hc : ContinuousAt (fun θ => (densityWeightedScore_integrable (f θ) (hf θ) (s θ)).toL1
      (densityWeightedScore (f θ) (s θ))) θ₀) (x₀ : X) :
    Tendsto (fun η => (localInformationError (fun θ => diameterInformationRegion (s θ)) θ₀ η).toReal)
      (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 0) :=
  (localInformationError_toReal_tendsto_zero _ θ₀
    (density_informationError_tendsto_zero f hf s hc x₀)).mono_left nhdsWithin_le_nhds
end FormalDP
end

end

section

/-! Same-statistic beta continuity, needed for the double limit in
`eq:unified-constant-fisher-limit`. This is not a Hausdorff continuity theorem. -/
noncomputable section
open MeasureTheory
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {d p : ℕ}

def unifiedStatisticPath (s : Score μ p) (Φ : UnitDiameterStatistic X (E d))
    (β : Set.Icc (0 : ℝ) 1) : Matrix (Fin p) (Fin p) ℝ :=
  unifiedStatisticInformation s Φ β.property

theorem unifiedStatisticPath_continuousAt_interior (s : Score μ p) (Φ : UnitDiameterStatistic X (E d))
    (β : Set.Icc (0 : ℝ) 1) (hβ : (β : ℝ) < 1) :
    ContinuousAt (unifiedStatisticPath s Φ) β :=
  unifiedMatrixPath_continuousAt_interior _ _ β hβ

theorem unifiedStatisticPath_continuous_of_covariance_posDef (s : Score μ p)
    (Φ : UnitDiameterStatistic X (E d)) (hV : (statisticCovarianceMatrix Φ μ).PosDef) :
    Continuous (unifiedStatisticPath s Φ) :=
  unifiedMatrixPath_continuous_of_posDef _ hV

/-- Finite inverse loss is continuous at a nonsingular information point. -/
theorem unifiedStatisticPath_loss_continuousAt (s : Score μ p) (Φ : UnitDiameterStatistic X (E d))
    (W : Matrix (Fin p) (Fin p) ℝ) (hV : (statisticCovarianceMatrix Φ μ).PosDef)
    (β : Set.Icc (0 : ℝ) 1) (hH : (unifiedStatisticPath s Φ β).PosDef) :
    ContinuousAt (fun b => finiteInverseLoss W (unifiedStatisticPath s Φ b)) β :=
  (finiteInverseLoss_continuousAt W hH).comp
    (unifiedStatisticPath_continuous_of_covariance_posDef s Φ hV).continuousAt

/-- The actual normalized truncated covariance is eventually positive definite. -/
theorem truncatedStatisticCovariance_eventually_posDef (s : Score μ p)
    (hI : (operatorMatrix p (fisherInformation s)).PosDef) :
    ∀ᶠ n : ℕ in Filter.atTop, (statisticCovarianceMatrix (truncatedScoreStatistic s n) μ).PosDef := by
  filter_upwards [truncatedCovarianceMatrix_eventually_posDef s hI] with n hn
  rw [statisticCovarianceMatrix_truncated]
  exact hn.smul (by positivity)

/-- The actual sampling information is eventually positive definite as well. -/
theorem truncatedSamplingInformation_eventually_posDef (s : Score μ p)
    (hI : (operatorMatrix p (fisherInformation s)).PosDef) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (unifiedStatisticPath s (truncatedScoreStatistic s n) ⟨1, by norm_num⟩).PosDef := by
  have hd := (continuous_id.matrix_det.tendsto _).comp (truncated_sampling_information_tendsto s hI)
  filter_upwards [hd.eventually (eventually_gt_nhds hI.det_pos)] with n hn
  exact (unifiedStatisticInformation_posSemidef s (truncatedScoreStatistic s n) _).posDef_iff_det_ne_zero.mpr hn.ne'

/-- The fixed-truncation endpoint continuity required before taking the truncation limit. -/
theorem truncatedSamplingLoss_eventually_continuousAt (s : Score μ p)
    (W : Matrix (Fin p) (Fin p) ℝ) (hI : (operatorMatrix p (fisherInformation s)).PosDef) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ContinuousAt (fun b => finiteInverseLoss W (unifiedStatisticPath s (truncatedScoreStatistic s n) b))
        (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1) := by
  filter_upwards [truncatedStatisticCovariance_eventually_posDef s hI,
    truncatedSamplingInformation_eventually_posDef s hI] with n hV hH
  exact unifiedStatisticPath_loss_continuousAt s (truncatedScoreStatistic s n) W hV _ hH

/-- The outer truncation limit of finite sampling losses. -/
theorem truncatedSamplingLoss_tendsto (s : Score μ p) (W : Matrix (Fin p) (Fin p) ℝ)
    (hI : (operatorMatrix p (fisherInformation s)).PosDef) :
    Filter.Tendsto (fun n => finiteInverseLoss W
      (unifiedStatisticPath s (truncatedScoreStatistic s n) ⟨1, by norm_num⟩))
      Filter.atTop (nhds (finiteInverseLoss W (operatorMatrix p (fisherInformation s)))) :=
  (finiteInverseLoss_continuousAt W hI).tendsto.comp (truncated_sampling_information_tendsto s hI)
end FormalDP
end

end

section

noncomputable section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ}
namespace C1DensityScoreModel
variable {U : Set (E p)} (M : C1DensityScoreModel μ U)
/-- First conclusion of `lem:score-density-stability` for the C1 model. -/
theorem traceCoefficient_locally_bounded (θ₀ : U) :
    ∀ᶠ θ in 𝓝 θ₀, traceInformationEnvelope (M.score θ) ≤
      (Real.sqrt p * ((∫ x, ‖densityWeightedScore (M.density θ₀.val) (M.score θ₀) x‖ ∂μ) + 1)) ^ 2 := by
  let x₀ : X := Classical.choice (nonempty_of_isProbabilityMeasure
    (μ.withDensity fun x => M.density θ₀.val x))
  exact density_traceInformationEnvelope_locally_bounded
    (fun θ : U => M.density θ.val) M.measurable_density M.score
    M.continuous_densityScore.continuousAt x₀

/-- Second conclusion, including full closures and all parameters in the closed ball. -/
theorem informationError_right_limit (θ₀ : U) :
    Tendsto (fun η => (localInformationError (fun θ : U => diameterInformationRegion (M.score θ)) θ₀ η).toReal)
      (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 0) := by
  let x₀ : X := Classical.choice (nonempty_of_isProbabilityMeasure
    (μ.withDensity fun x => M.density θ₀.val x))
  exact density_informationError_real_right_limit
    (fun θ : U => M.density θ.val) M.measurable_density M.score
    M.continuous_densityScore.continuousAt x₀

/-- The real-valued conclusion is backed by actual finite extended errors near zero. -/
theorem informationError_eventually_finite (θ₀ : U) :
    ∀ᶠ η in 𝓝 (0 : ℝ),
      localInformationError (fun θ : U => diameterInformationRegion (M.score θ)) θ₀ η < ∞ := by
  let x₀ : X := Classical.choice (nonempty_of_isProbabilityMeasure
    (μ.withDensity fun x => M.density θ₀.val x))
  exact density_informationError_eventually_finite
    (fun θ : U => M.density θ.val) M.measurable_density M.score
    M.continuous_densityScore.continuousAt x₀
end C1DensityScoreModel
end FormalDP
end

end

section

/-! Uniform quadratic stability on beta intervals bounded away from one,
a step toward the Hausdorff estimate in `lem:unified-beta-monotonicity`. -/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {d p : ℕ}

theorem statisticMixedCovariance_coercive (Φ : UnitDiameterStatistic X (E d))
    {β b : ℝ} (hβ : 0 ≤ β) (hβb : β ≤ b) (u : E d) :
    ((1 - b) / 2) * ‖u‖^2 ≤ ⟪u, statisticMixedCovarianceOperator Φ μ β u⟫ := by
  rw [statisticMixedCovarianceOperator_quadratic]
  have hv := mul_nonneg hβ (ProbabilityTheory.variance_nonneg (fun x => ⟪Φ.toFun x, u⟫) μ)
  nlinarith [sq_nonneg ‖u‖]

theorem statisticMixedCovariance_quadratic_diff (Φ : UnitDiameterStatistic X (E d)) (β γ : ℝ) (u : E d) :
    |⟪u, (statisticMixedCovarianceOperator Φ μ β - statisticMixedCovarianceOperator Φ μ γ) u⟫| ≤
      (|β - γ| / 2) * ‖u‖^2 := by
  have hv := statisticCovarianceOperator_quadratic_le (μ := μ) Φ u
  rw [statisticCovariance_quadratic_eq_variance] at hv
  have hn := ProbabilityTheory.variance_nonneg (fun x => ⟪Φ.toFun x, u⟫) μ
  change |⟪u, statisticMixedCovarianceOperator Φ μ β u - statisticMixedCovarianceOperator Φ μ γ u⟫| ≤ _
  rw [inner_sub_right, statisticMixedCovarianceOperator_quadratic, statisticMixedCovarianceOperator_quadratic]
  have he : β * ProbabilityTheory.variance (fun x => ⟪Φ.toFun x, u⟫) μ + (1 - β) / 2 * ‖u‖^2 -
      (γ * ProbabilityTheory.variance (fun x => ⟪Φ.toFun x, u⟫) μ + (1 - γ) / 2 * ‖u‖^2) =
      (β - γ) * (ProbabilityTheory.variance (fun x => ⟪Φ.toFun x, u⟫) μ - ‖u‖^2 / 2) := by ring
  rw [he, abs_mul]
  have ha : |ProbabilityTheory.variance (fun x => ⟪Φ.toFun x, u⟫) μ - ‖u‖^2 / 2| ≤ ‖u‖^2 / 2 := by
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg ‖u‖]
  calc
    _ ≤ |β - γ| * (‖u‖^2 / 2) := mul_le_mul_of_nonneg_left ha (abs_nonneg _)
    _ = _ := by ring

/-- Same-statistic directional information has a bound independent of output dimension. -/
theorem unifiedInformation_quadratic_stability (s : Score μ p) (Φ : UnitDiameterStatistic X (E d))
    {β γ b : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    (hβb : β ≤ b) (hγb : γ ≤ b) (hb : b < 1) (h : E p) :
    |⟪h, unifiedInformationOperator s Φ hβ h⟫ - ⟪h, unifiedInformationOperator s Φ hγ h⟫| ≤
      (|β - γ| / 2) * (‖scoreOperator s Φ.toFun (Φ.memLp μ 2) h‖ / ((1 - b) / 2))^2 := by
  rw [unifiedInformationOperator_quadratic, unifiedInformationOperator_quadratic]
  apply normal_energy_abs_sub_le
    (statisticMixedCovarianceOperator_positiveSemidefinite Φ hβ)
    (statisticMixedCovarianceOperator_positiveSemidefinite Φ hγ)
    (unified_rangeInverse_normal_equation s Φ hβ h)
    (unified_rangeInverse_normal_equation s Φ hγ h) (by positivity)
  · exact normal_norm_le_of_coercive (by linarith)
      (statisticMixedCovariance_coercive Φ hβ.1 hβb)
      (unified_rangeInverse_normal_equation s Φ hβ h)
  · exact normal_norm_le_of_coercive (by linarith)
      (statisticMixedCovariance_coercive Φ hγ.1 hγb)
      (unified_rangeInverse_normal_equation s Φ hγ h)
  · exact statisticMixedCovariance_quadratic_diff Φ β γ

/-- One quadratic Lipschitz constant works for every globally diameter-one statistic.
Only the fixed score distribution and the beta cutoff enter the constant. -/
theorem unifiedInformation_quadratic_uniform_stability (s : Score μ p) (Φ : UnitDiameterStatistic X (E d))
    {β γ b : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    (hβb : β ≤ b) (hγb : γ ≤ b) (hb : b < 1) (h : E p) :
    |⟪h, unifiedInformationOperator s Φ hβ h⟫ - ⟪h, unifiedInformationOperator s Φ hγ h⟫| ≤
      ((scoreNormMean s / ((1 - b) / 2))^2 / 2) * |β - γ| * ‖h‖^2 := by
  have hc : 0 < (1 - b) / 2 := by linarith
  have ha : ‖scoreOperator s Φ.toFun (Φ.memLp μ 2) h‖ ≤ scoreNormMean s * ‖h‖ :=
    (scoreOperator s Φ.toFun (Φ.memLp μ 2)).le_opNorm h |>.trans
      (mul_le_mul_of_nonneg_right (scoreOperator_norm_le s Φ) (norm_nonneg h))
  have hd := div_le_div_of_nonneg_right ha hc.le
  have hq := (sq_le_sq₀ (div_nonneg (norm_nonneg _) hc.le)
    (div_nonneg (mul_nonneg (scoreNormMean_nonneg s) (norm_nonneg h)) hc.le)).mpr hd
  calc
    _ ≤ (|β - γ| / 2) * (‖scoreOperator s Φ.toFun (Φ.memLp μ 2) h‖ / ((1 - b) / 2))^2 :=
      unifiedInformation_quadratic_stability s Φ hβ hγ hβb hγb hb h
    _ ≤ (|β - γ| / 2) * ((scoreNormMean s * ‖h‖) / ((1 - b) / 2))^2 :=
      mul_le_mul_of_nonneg_left hq (by positivity)
    _ = _ := by ring

/-- Uniform operator-norm control for the same statistic, before passing to closures. -/
theorem unifiedInformation_operator_stability (s : Score μ p) (Φ : UnitDiameterStatistic X (E d))
    {β γ b : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    (hβb : β ≤ b) (hγb : γ ≤ b) (hb : b < 1) :
    ‖unifiedInformationOperator s Φ hβ - unifiedInformationOperator s Φ hγ‖ ≤
      ((scoreNormMean s / ((1 - b) / 2))^2 / 2) * |β - γ| := by
  apply selfAdjoint_norm_le_of_quadratic
  · simp only [map_sub, (unifiedInformationOperator_positiveSemidefinite s Φ hβ).1,
      (unifiedInformationOperator_positiveSemidefinite s Φ hγ).1]
  · positivity
  · intro h
    change |⟪h, unifiedInformationOperator s Φ hβ h - unifiedInformationOperator s Φ hγ h⟫| ≤ _
    rw [inner_sub_right]
    exact unifiedInformation_quadratic_uniform_stability s Φ hβ hγ hβb hγb hb h
end FormalDP
end

end
