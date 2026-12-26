import FormalDP.LinearAlgebra.Variational
import FormalDP.Statistics.Scores.Basic
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.FiniteDimension
import FormalDP.LinearAlgebra.Factorization
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import FormalDP.Probability.BoundedStatistics
import FormalDP.LinearAlgebra.Operators
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Papers / PreciseEfficiency / Geometry / Diameter / Region

Direct sums realize convex combinations of Gram matrices under a diameter constraint.
-/

section

/-! Direct sums implementing the generating-matrix convex combination in
`prop:dc-info-prop` (ii). The product carries the Hilbert (L²) norm. -/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace FormalDP
variable {X H K : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

abbrev HilbertSum (H K : Type*) := WithLp 2 (H × K)

def pairStatistic (a b : ℝ) (Φ : X → H) (Ψ : X → K) (x : X) : HilbertSum H K :=
  WithLp.toLp 2 (a • Φ x, b • Ψ x)

omit [CompleteSpace H] [CompleteSpace K] in
theorem pairStatistic_memLp {μ : Measure X} {Φ : X → H} {Ψ : X → K}
    (hΦ : MemLp Φ 2 μ) (hΨ : MemLp Ψ 2 μ) (a b : ℝ) :
    MemLp (pairStatistic a b Φ Ψ) 2 μ := by
  exact memLp_prodLp_iff.mpr ⟨hΦ.const_smul a, hΨ.const_smul b⟩

omit [MeasurableSpace X] [CompleteSpace H] [CompleteSpace K] in
theorem pairStatistic_diameter {Φ : X → H} {Ψ : X → K}
    (hΦ : DiameterLE Φ 1) (hΨ : DiameterLE Ψ 1)
    (a b : ℝ) (hab : a ^ 2 + b ^ 2 ≤ 1) :
    DiameterLE (pairStatistic a b Φ Ψ) 1 := by
  intro x y
  have h₁ : ‖Φ x - Φ y‖ ^ 2 ≤ 1 := by nlinarith [hΦ x y, norm_nonneg (Φ x - Φ y)]
  have h₂ : ‖Ψ x - Ψ y‖ ^ 2 ≤ 1 := by nlinarith [hΨ x y, norm_nonneg (Ψ x - Ψ y)]
  have heq : ‖pairStatistic a b Φ Ψ x - pairStatistic a b Φ Ψ y‖ ^ 2 =
      a ^ 2 * ‖Φ x - Φ y‖ ^ 2 + b ^ 2 * ‖Ψ x - Ψ y‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp [pairStatistic, ← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have ha := mul_le_mul_of_nonneg_left h₁ (sq_nonneg a)
  have hb := mul_le_mul_of_nonneg_left h₂ (sq_nonneg b)
  nlinarith [norm_nonneg (pairStatistic a b Φ Ψ x - pairStatistic a b Φ Ψ y)]

variable {μ : Measure X} [IsProbabilityMeasure μ] {p : ℕ}

omit [IsProbabilityMeasure μ] in
theorem scoreOperator_pair_apply (s : Score μ p) {Φ : X → H} {Ψ : X → K}
    (hΦ : MemLp Φ 2 μ) (hΨ : MemLp Ψ 2 μ) (a b : ℝ) (h : E p) :
    scoreOperator s (pairStatistic a b Φ Ψ) (pairStatistic_memLp hΦ hΨ a b) h =
      WithLp.toLp 2 (a • scoreOperator s Φ hΦ h, b • scoreOperator s Ψ hΨ h) := by
  apply (WithLp.equiv 2 (H × K)).injective
  apply Prod.ext
  · change (∫ x, ⟪s.toFun x, h⟫ • pairStatistic a b Φ Ψ x ∂μ).fst = _
    rw [fst_integral_withLp (score_integrand_integrable s (pairStatistic_memLp hΦ hΨ a b) h)]
    simp [pairStatistic, smul_comm (⟪_, _⟫ : ℝ) a, integral_smul, scoreOperator_apply]
  · change (∫ x, ⟪s.toFun x, h⟫ • pairStatistic a b Φ Ψ x ∂μ).snd = _
    rw [snd_integral_withLp (score_integrand_integrable s (pairStatistic_memLp hΦ hΨ a b) h)]
    simp [pairStatistic, smul_comm (⟪_, _⟫ : ℝ) b, integral_smul, scoreOperator_apply]

omit [IsProbabilityMeasure μ] in
theorem gram_pair (s : Score μ p) {Φ : X → H} {Ψ : X → K}
    (hΦ : MemLp Φ 2 μ) (hΨ : MemLp Ψ 2 μ) (a b : ℝ) :
    gram (scoreOperator s (pairStatistic a b Φ Ψ) (pairStatistic_memLp hΦ hΨ a b)) =
      a ^ 2 • gram (scoreOperator s Φ hΦ) + b ^ 2 • gram (scoreOperator s Ψ hΨ) := by
  apply ContinuousLinearMap.ext
  intro k
  apply ext_inner_left ℝ
  intro h
  rw [gram_inner, scoreOperator_pair_apply s hΦ hΨ a b h,
    scoreOperator_pair_apply s hΦ hΨ a b k]
  simp [WithLp.prod_inner_apply, inner_add_right, inner_smul_right,
    inner_smul_left, pow_two, mul_assoc]

local instance : MeasurableSpace (HilbertSum H K) := borel _
local instance : BorelSpace (HilbertSum H K) := ⟨rfl⟩

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]

/-- Both endpoints λ = 0 and λ = 1 are included. -/
def UnitDiameterStatistic.mix (Φ : UnitDiameterStatistic X H) (Ψ : UnitDiameterStatistic X K)
    (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) : UnitDiameterStatistic X (HilbertSum H K) where
  toFun := pairStatistic (Real.sqrt t) (Real.sqrt (1-t)) Φ.toFun Ψ.toFun
  measurable_toFun := by
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ H K).symm.continuous.measurable.comp
      ((Φ.measurable_toFun.const_smul _).prodMk (Ψ.measurable_toFun.const_smul _))
  diameter_le := pairStatistic_diameter Φ.diameter_le Ψ.diameter_le _ _ (by
    rw [Real.sq_sqrt ht₀, Real.sq_sqrt (by linarith : 0 ≤ 1-t)]
    linarith)

theorem gram_mix (s : Score μ p) (Φ : UnitDiameterStatistic X H) (Ψ : UnitDiameterStatistic X K)
    (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    gram (scoreOperator s (Φ.mix Ψ t ht₀ ht₁).toFun ((Φ.mix Ψ t ht₀ ht₁).memLp μ 2)) =
      t • gram (scoreOperator s Φ.toFun (Φ.memLp μ 2)) +
      (1-t) • gram (scoreOperator s Ψ.toFun (Ψ.memLp μ 2)) := by
  change gram (scoreOperator s (pairStatistic _ _ _ _) _) = _
  rw [gram_pair, Real.sq_sqrt ht₀, Real.sq_sqrt (by linarith : 0 ≤ 1-t)]

/-- Every finite-dimensional Hilbert-valued statistic has a Euclidean representation.
This changes coordinates only; it is not the dimension-p Hilbert compression lemma. -/
def UnitDiameterStatistic.euclidean [FiniteDimensional ℝ H] (Φ : UnitDiameterStatistic X H) :
    UnitDiameterStatistic X (E (Module.finrank ℝ H)) :=
  Φ.map (stdOrthonormalBasis ℝ H).repr.toLinearIsometry.toContinuousLinearMap
    (stdOrthonormalBasis ℝ H).repr.toLinearIsometry.norm_toContinuousLinearMap_le

theorem gram_euclidean [FiniteDimensional ℝ H] (s : Score μ p) (Φ : UnitDiameterStatistic X H) :
    gram (scoreOperator s Φ.euclidean.toFun (Φ.euclidean.memLp μ 2)) =
      gram (scoreOperator s Φ.toFun (Φ.memLp μ 2)) := by
  change gram (scoreOperator s (fun x =>
    (stdOrthonormalBasis ℝ H).repr.toLinearIsometry.toContinuousLinearMap (Φ.toFun x)) _) = _
  rw [scoreOperator_map s (Φ.memLp μ 2), gram_isometry]

/-- A convex combination is realized by an actual globally measurable finite-dimensional
statistic, with no almost-everywhere replacement and with both endpoints allowed. -/
theorem exists_statistic_convexCombination (s : Score μ p) {d e : ℕ}
    (Φ : UnitDiameterStatistic X (E d)) (Ψ : UnitDiameterStatistic X (E e))
    (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    ∃ (n : ℕ) (Ξ : UnitDiameterStatistic X (E n)),
      gram (scoreOperator s Ξ.toFun (Ξ.memLp μ 2)) =
        t • gram (scoreOperator s Φ.toFun (Φ.memLp μ 2)) +
        (1-t) • gram (scoreOperator s Ψ.toFun (Ψ.memLp μ 2)) := by
  refine ⟨_, (Φ.mix Ψ t ht₀ ht₁).euclidean, ?_⟩
  rw [gram_euclidean, gram_mix]
end FormalDP
end

end

section

/-! `def:diameter-score`: Euclidean generators and their operator-norm closure.
`prop:dc-info-prop` (ii): nonemptiness and convexity. Compactness and downward closure are proved in downstream geometry modules. -/
noncomputable section
open MeasureTheory
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {p : ℕ}

def diameterInformationGenerators (s : Score μ p) : Set (E p →L[ℝ] E p) :=
  {J | ∃ (d : ℕ) (Φ : UnitDiameterStatistic X (E d)), J = gram (scoreOperator s Φ.toFun (Φ.memLp μ 2))}

def diameterInformationRegion (s : Score μ p) : Set (E p →L[ℝ] E p) :=
  closure (diameterInformationGenerators s)

theorem zero_mem_diameterInformationGenerators (s : Score μ p) : 0 ∈ diameterInformationGenerators s := by
  refine ⟨0, UnitDiameterStatistic.const 0, ?_⟩
  exact (constant_information_zero s (0 : E 0)).symm

theorem diameterInformationGenerators_positiveSemidefinite (s : Score μ p)
    {J : E p →L[ℝ] E p} (hJ : J ∈ diameterInformationGenerators s) : PositiveSemidefinite J := by
  obtain ⟨d, Φ, rfl⟩ := hJ
  exact gram_positiveSemidefinite _

theorem diameterInformationGenerators_convex (s : Score μ p) : Convex ℝ (diameterInformationGenerators s) := by
  intro J hJ K hK a b ha hb hab
  obtain ⟨d, Φ, rfl⟩ := hJ
  obtain ⟨e, Ψ, rfl⟩ := hK
  have ha₁ : a ≤ 1 := by linarith
  obtain ⟨n, Ξ, hΞ⟩ := exists_statistic_convexCombination s Φ Ψ a ha ha₁
  refine ⟨n, Ξ, ?_⟩
  have heq : b = 1-a := by linarith
  simpa only [heq] using hΞ.symm

theorem diameterInformationRegion_nonempty (s : Score μ p) : (diameterInformationRegion s).Nonempty :=
  ⟨0, subset_closure (zero_mem_diameterInformationGenerators s)⟩

theorem diameterInformationRegion_convex (s : Score μ p) : Convex ℝ (diameterInformationRegion s) :=
  (diameterInformationGenerators_convex s).closure

theorem diameterInformationRegion_closed (s : Score μ p) : IsClosed (diameterInformationRegion s) :=
  isClosed_closure
end FormalDP
end

end

section

/-! Fixed-distribution part of `prop:dc-info-prop` (ii).
The operator-norm bound below uses the first absolute score moment; it is
sufficient for compactness and is not the manuscript's sharper Fisher bound. -/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {p : ℕ}

theorem diameterInformationRegion_positiveSemidefinite (s : Score μ p)
    {J : E p →L[ℝ] E p} (hJ : J ∈ diameterInformationRegion s) : PositiveSemidefinite J :=
  (closure_minimal (fun _ h => diameterInformationGenerators_positiveSemidefinite s h)
    positiveSemidefinite_isClosed) hJ

theorem diameterInformationGenerators_norm_le (s : Score μ p)
    {J : E p →L[ℝ] E p} (hJ : J ∈ diameterInformationGenerators s) :
    ‖J‖ ≤ scoreNormMean s ^ 2 := by
  obtain ⟨d, Φ, rfl⟩ := hJ
  rw [gram, ContinuousLinearMap.norm_adjoint_comp_self]
  have hb := scoreOperator_norm_le s Φ
  nlinarith [norm_nonneg (scoreOperator s Φ.toFun (Φ.memLp μ 2))]

theorem diameterInformationRegion_norm_le (s : Score μ p)
    {J : E p →L[ℝ] E p} (hJ : J ∈ diameterInformationRegion s) :
    ‖J‖ ≤ scoreNormMean s ^ 2 :=
  (closure_minimal (fun _ h => diameterInformationGenerators_norm_le s h)
    (isClosed_le continuous_norm continuous_const)) hJ

theorem diameterInformationRegion_isCompact (s : Score μ p) : IsCompact (diameterInformationRegion s) := by
  apply Metric.isCompact_of_isClosed_isBounded (diameterInformationRegion_closed s)
  exact isBounded_iff_forall_norm_le.mpr ⟨scoreNormMean s ^ 2, fun _ h => diameterInformationRegion_norm_le s h⟩
end FormalDP
end

end

section

/-! `lem:hilbert-compression`, at the fixed-distribution centered L² interface.
The construction acts on actual functions and preserves global diameter. -/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace FormalDP

variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H]
  {μ : Measure X} [IsProbabilityMeasure μ] {p : ℕ}

omit [IsProbabilityMeasure μ] in
/-- No separability assumption on the ambient Hilbert space is needed:
measurability and the finite second moment are explicit hypotheses. -/
theorem hilbert_compression [MeasurableSpace H] [BorelSpace H]
    (s : Score μ p) {Φ : X → H} (hm : Measurable Φ) (hΦ : MemLp Φ 2 μ) :
    ∃ (Ψ : X → E p) (hΨ : MemLp Ψ 2 μ), Measurable Ψ ∧
      diameter Ψ ≤ diameter Φ ∧
      gram (scoreOperator s Ψ hΨ) = gram (scoreOperator s Φ hΦ) := by
  obtain ⟨T, hT, hgram⟩ := exists_gram_compression (scoreOperator s Φ hΦ)
  refine ⟨fun x => T (Φ x), hΦ.continuousLinearMap_comp T,
    T.continuous.measurable.comp hm, ?_, ?_⟩
  · exact diameter_linear_contraction Φ T hT
  · rw [scoreOperator_map]
    exact hgram

theorem diameterInformationGenerators_fixed_dimension (s : Score μ p) :
    diameterInformationGenerators s =
      {J | ∃ Φ : UnitDiameterStatistic X (E p), J = gram (scoreOperator s Φ.toFun (Φ.memLp μ 2))} := by
  ext J
  constructor
  · rintro ⟨d, Φ, rfl⟩
    obtain ⟨T, hT, hg⟩ := exists_gram_compression (scoreOperator s Φ.toFun (Φ.memLp μ 2))
    refine ⟨Φ.map T hT, ?_⟩
    change _ = gram (scoreOperator s (fun x => T (Φ.toFun x)) _)
    rw [scoreOperator_map]
    exact hg.symm
  · rintro ⟨Φ, rfl⟩
    exact ⟨p, Φ, rfl⟩

theorem diameterInformationRegion_fixed_dimension (s : Score μ p) :
    diameterInformationRegion s = closure
      {J | ∃ Φ : UnitDiameterStatistic X (E p), J = gram (scoreOperator s Φ.toFun (Φ.memLp μ 2))} := by
  rw [diameterInformationRegion, diameterInformationGenerators_fixed_dimension]
end FormalDP
end

end

section

/-! Fixed-distribution direction envelope in `prop:directional-envelope-tv`.
The parameter-family total-variation derivative is a separate model theorem. -/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {p : ℕ}

/-- Absolute first moment of the score in one direction. -/
def directionalMoment (s : Score μ p) (h : E p) : ℝ := ∫ x, |⟪s.toFun x, h⟫| ∂μ

omit [IsProbabilityMeasure μ] in
theorem directionalMoment_nonneg (s : Score μ p) (h : E p) :
    0 ≤ directionalMoment s h := integral_nonneg fun _ => abs_nonneg _

theorem scoreOperator_directional_bound (s : Score μ p) {d : ℕ}
    (Φ : UnitDiameterStatistic X (E d)) (h : E p) :
    ‖scoreOperator s Φ.toFun (Φ.memLp μ 2) h‖ ≤ directionalMoment s h / 2 := by
  let v := scoreOperator s Φ.toFun (Φ.memLp μ 2) h
  have hd : DiameterLE (fun x => ⟪Φ.toFun x, v⟫) ‖v‖ := by
    intro x y
    calc
      ‖⟪Φ.toFun x, v⟫ - ⟪Φ.toFun y, v⟫‖ = ‖⟪Φ.toFun x - Φ.toFun y, v⟫‖ := by
        rw [inner_sub_left]
      _ ≤ ‖Φ.toFun x - Φ.toFun y‖ * ‖v‖ := norm_inner_le_norm _ _
      _ ≤ ‖v‖ := by nlinarith [Φ.diameter_le x y, norm_nonneg v]
  have hb := abs_integral_mul_le_half_diameter ((Φ.memLp μ 2).inner_const v)
    (s.memLp.inner_const h) hd (score_mean_inner s h)
  have hi : (∫ x, ⟪s.toFun x, h⟫ * ⟪Φ.toFun x, v⟫ ∂μ) = ⟪v, v⟫ := by
    calc
      _ = ∫ x, ⟪v, ⟪s.toFun x, h⟫ • Φ.toFun x⟫ ∂μ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => by
          dsimp only
          rw [inner_smul_right, real_inner_comm v]
      _ = ⟪v, v⟫ := integral_inner (score_integrand_integrable s (Φ.memLp μ 2) h) v
  rw [hi, real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at hb
  change ‖v‖ ≤ directionalMoment s h / 2
  change ‖v‖ ^ 2 ≤ ‖v‖ / 2 * directionalMoment s h at hb
  nlinarith [norm_nonneg v, directionalMoment_nonneg s h]

theorem diameterInformationGenerators_directional_bound (s : Score μ p) (h : E p)
    {J : E p →L[ℝ] E p} (hJ : J ∈ diameterInformationGenerators s) :
    ⟪h, J h⟫ ≤ (directionalMoment s h / 2) ^ 2 := by
  obtain ⟨d, Φ, rfl⟩ := hJ
  rw [gram_inner, real_inner_self_eq_norm_sq]
  have hb := scoreOperator_directional_bound s Φ h
  nlinarith [norm_nonneg (scoreOperator s Φ.toFun (Φ.memLp μ 2) h)]

theorem diameterInformationRegion_directional_bound (s : Score μ p) (h : E p)
    {J : E p →L[ℝ] E p} (hJ : J ∈ diameterInformationRegion s) :
    ⟪h, J h⟫ ≤ (directionalMoment s h / 2) ^ 2 := by
  refine closure_minimal (t := {J : E p →L[ℝ] E p | ⟪h, J h⟫ ≤ (directionalMoment s h / 2) ^ 2}) (fun J hJ => diameterInformationGenerators_directional_bound s h hJ) ?_ hJ
  exact isClosed_le (show Continuous (fun J : E p →L[ℝ] E p => ⟪h, J h⟫) from
    continuous_const.inner (by fun_prop)) continuous_const

/-- A globally measurable representative of the directional score. -/
def measurableDirectionalScore (s : Score μ p) (h : E p) : X → ℝ :=
  (s.memLp.inner_const h).aestronglyMeasurable.mk (fun x => ⟪s.toFun x, h⟫)

omit [IsProbabilityMeasure μ] in
theorem measurable_directionalScore (s : Score μ p) (h : E p) :
    Measurable (measurableDirectionalScore s h) :=
  (s.memLp.inner_const h).aestronglyMeasurable.stronglyMeasurable_mk.measurable

omit [IsProbabilityMeasure μ] in
theorem directionalScore_ae_eq (s : Score μ p) (h : E p) :
    (fun x => ⟪s.toFun x, h⟫) =ᵐ[μ] measurableDirectionalScore s h :=
  (s.memLp.inner_const h).aestronglyMeasurable.ae_eq_mk

/-- An actual measurable half-sign statistic, with the convention sign(0) = 0. -/
def signStatistic (s : Score μ p) (h : E p) : UnitDiameterStatistic X ℝ where
  toFun := fun x => halfSign (measurableDirectionalScore s h x)
  measurable_toFun := measurable_halfSign.comp (measurable_directionalScore s h)
  diameter_le := by
    intro x y
    change |halfSign (measurableDirectionalScore s h x) -
      halfSign (measurableDirectionalScore s h y)| ≤ 1
    have hx := halfSign_abs_le (measurableDirectionalScore s h x)
    have hy := halfSign_abs_le (measurableDirectionalScore s h y)
    exact (abs_sub _ _).trans (by linarith)

theorem scoreOperator_signStatistic (s : Score μ p) (h : E p) :
    scoreOperator s (signStatistic s h).toFun ((signStatistic s h).memLp μ 2) h =
      directionalMoment s h / 2 := by
  rw [scoreOperator_apply]
  calc
    _ = ∫ x, |⟪s.toFun x, h⟫| / 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [directionalScore_ae_eq s h] with x hx
      change ⟪s.toFun x, h⟫ * halfSign (measurableDirectionalScore s h x) = _
      rw [← hx, mul_halfSign]
    _ = directionalMoment s h / 2 := integral_div _ _

theorem exists_informationGenerator_directional_max (s : Score μ p) (h : E p) :
    ∃ J ∈ diameterInformationGenerators s, ⟪h, J h⟫ = (directionalMoment s h / 2) ^ 2 := by
  let Φ := signStatistic s h
  refine ⟨gram (scoreOperator s Φ.toFun (Φ.memLp μ 2)), ?_, ?_⟩
  · exact ⟨_, Φ.euclidean, (gram_euclidean s Φ).symm⟩
  · rw [gram_inner, scoreOperator_signStatistic]
    rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (directionalMoment_nonneg s h) (by norm_num))]

/-- The upper endpoint is attained by a scalar statistic, not just by a limit. -/
theorem directionalEnvelope_isGreatest (s : Score μ p) (h : E p) :
    IsGreatest ((fun J : E p →L[ℝ] E p => ⟪h, J h⟫) '' diameterInformationRegion s)
      ((directionalMoment s h / 2) ^ 2) := by
  obtain ⟨J, hJ, heq⟩ := exists_informationGenerator_directional_max s h
  refine ⟨⟨J, subset_closure hJ, heq⟩, ?_⟩
  rintro _ ⟨K, hK, rfl⟩
  exact diameterInformationRegion_directional_bound s h hK

/-- `eq:directional-info-envelope`, under the fixed-distribution interface. -/
theorem directionalEnvelope_eq (s : Score μ p) (h : E p) :
    sSup ((fun J : E p →L[ℝ] E p => ⟪h, J h⟫) '' diameterInformationRegion s) =
      (directionalMoment s h / 2) ^ 2 :=
  (directionalEnvelope_isGreatest s h).csSup_eq

/-- All values between zero and the attained directional endpoint occur. -/
theorem directionalInformationRange_eq_Icc (s : Score μ p) (h : E p) :
    (fun J : E p →L[ℝ] E p => ⟪h, J h⟫) '' diameterInformationRegion s =
      Set.Icc 0 ((directionalMoment s h / 2) ^ 2) := by
  ext r
  constructor
  · rintro ⟨J, hJ, rfl⟩
    exact ⟨(diameterInformationRegion_positiveSemidefinite s hJ).2 h,
      diameterInformationRegion_directional_bound s h hJ⟩
  · rintro ⟨hr₀, hr₁⟩
    let c := (directionalMoment s h / 2) ^ 2
    have hc₀ : 0 ≤ c := sq_nonneg _
    by_cases hc : c = 0
    · have hr : r = 0 := by change r ≤ c at hr₁; linarith
      refine ⟨0, subset_closure (zero_mem_diameterInformationGenerators s), ?_⟩
      simp [hr]
    · have hcpos : 0 < c := lt_of_le_of_ne hc₀ (Ne.symm hc)
      obtain ⟨J, hJ, heq⟩ := exists_informationGenerator_directional_max s h
      have ht₀ : 0 ≤ r / c := div_nonneg hr₀ hc₀
      have ht₁ : r / c ≤ 1 := (div_le_one hcpos).mpr hr₁
      have hm := diameterInformationRegion_convex s (subset_closure (zero_mem_diameterInformationGenerators s))
        (subset_closure hJ) (sub_nonneg.mpr ht₁) ht₀ (by ring : (1 - r / c) + r / c = 1)
      refine ⟨(1 - r / c) • 0 + (r / c) • J, hm, ?_⟩
      change ⟪h, (1 - r / c) • (0 : E p) + (r / c) • J h⟫ = r
      rw [smul_zero, zero_add, inner_smul_right, heq]
      change r / c * c = r
      exact div_mul_cancel₀ r hc
end FormalDP
end

end

section

/-! General Hilbert statistics realize the original finite-dimensional information generators. -/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace FormalDP
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {p : ℕ}

/-- Real rescaling multiplies Gram information by the square of the scale. -/
theorem gram_real_smul (r : ℝ) (A : E p →L[ℝ] H) :
    gram (r • A) = r^2 • gram A := by
  apply ContinuousLinearMap.ext
  intro a
  apply ext_inner_left ℝ
  intro b
  simp only [gram_inner, smul_apply, inner_smul_right, real_inner_smul_left]
  ring

variable {X : Type*} [MeasurableSpace X] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] {P : Measure X} [IsProbabilityMeasure P]

/-- Compression realizes a Hilbert statistic's Gram as an actual Euclidean generator. -/
theorem hilbertStatistic_mem_diameterInformationGenerators (s : Score P p) (Φ : UnitDiameterStatistic X H) :
    gram (scoreOperator s Φ.toFun (Φ.memLp P 2)) ∈ diameterInformationGenerators s := by
  obtain ⟨T, hT, hg⟩ := exists_gram_compression (scoreOperator s Φ.toFun (Φ.memLp P 2))
  refine ⟨p, Φ.map T hT, ?_⟩
  change _ = gram (scoreOperator s (fun x => T (Φ.toFun x)) _)
  rw [scoreOperator_map]
  exact hg.symm
end FormalDP
end

end

section

/-! Matrix form of the closed information region, `def:diameter-score`.
Region constructions stay in the geometry layer, separate from matrix algebra. -/
noncomputable section
open MeasureTheory
namespace FormalDP
variable {p : ℕ}

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Exactly the closure of all finite-dimensional Gram matrices. -/
def diameterMatrixInformationRegion (s : Score μ p) : Set (Matrix (Fin p) (Fin p) ℝ) :=
  closure (operatorMatrix p '' diameterInformationGenerators s)

theorem diameterMatrixInformationRegion_eq_image (s : Score μ p) :
    diameterMatrixInformationRegion s = operatorMatrix p '' diameterInformationRegion s := by
  exact ((operatorMatrix p).toHomeomorph.image_closure (diameterInformationGenerators s)).symm

theorem diameterMatrixInformationRegion_isCompact (s : Score μ p) :
    IsCompact (diameterMatrixInformationRegion s) := by
  rw [diameterMatrixInformationRegion_eq_image]
  exact (diameterInformationRegion_isCompact s).image (operatorMatrix p).continuous

theorem diameterMatrixInformationRegion_posSemidef (s : Score μ p)
    {J : Matrix (Fin p) (Fin p) ℝ} (hJ : J ∈ diameterMatrixInformationRegion s) : J.PosSemidef := by
  rw [diameterMatrixInformationRegion_eq_image] at hJ
  obtain ⟨K, hK, rfl⟩ := hJ
  exact (operatorMatrix_posSemidef_iff K).mpr (diameterInformationRegion_positiveSemidefinite s hK)

theorem diameterMatrixInformationRegion_nonempty (s : Score μ p) :
    (diameterMatrixInformationRegion s).Nonempty := by
  rw [diameterMatrixInformationRegion_eq_image]
  exact (diameterInformationRegion_nonempty s).image _

theorem diameterMatrixInformationRegion_convex (s : Score μ p) :
    Convex ℝ (diameterMatrixInformationRegion s) := by
  rw [diameterMatrixInformationRegion_eq_image]
  exact (diameterInformationRegion_convex s).linear_image (operatorMatrix p).toLinearMap
end FormalDP
end

end

section

/-! The contraction factorization step needed for `prop:dc-info-prop` (iii).
This module includes square-root representation and generating-set downward closure.
The passage to the closed region is proved in `Papers.PreciseEfficiency.Geometry.Diameter.Region`. -/
noncomputable section
namespace FormalDP
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K] {p : ℕ}

open MeasureTheory in
/-- The dominated Gram is generated by applying an actual global contraction
 to the given statistic. No positive-definiteness assumption is needed. -/
theorem gram_mem_diameterInformationGenerators_of_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] (s : Score μ p) {d e : ℕ}
    (Φ : UnitDiameterStatistic X (E d)) (B : E p →L[ℝ] E e)
    (hBA : LoewnerLE (gram B) (gram (scoreOperator s Φ.toFun (Φ.memLp μ 2)))) :
    gram B ∈ diameterInformationGenerators s := by
  obtain ⟨T, hT, hcomp⟩ := exists_contraction_of_gram_le
    (scoreOperator s Φ.toFun (Φ.memLp μ 2)) B hBA
  refine ⟨e, Φ.map T hT, ?_⟩
  change _ = gram (scoreOperator s (fun x => T (Φ.toFun x)) _)
  rw [scoreOperator_map s (Φ.memLp μ 2), hcomp]

open MeasureTheory in
/-- Full downward closure for generating matrices. The closure case is separate. -/
theorem diameterInformationGenerators_downward_closed {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] (s : Score μ p)
    {J K : E p →L[ℝ] E p} (hJ : J ∈ diameterInformationGenerators s)
    (hK : PositiveSemidefinite K) (hKJ : LoewnerLE K J) :
    K ∈ diameterInformationGenerators s := by
  obtain ⟨B, rfl⟩ := positiveSemidefinite_exists_gram hK
  obtain ⟨d, Φ, rfl⟩ := hJ
  exact gram_mem_diameterInformationGenerators_of_le s Φ B hKJ
end FormalDP
end

end

section

/-! `prop:dc-info-prop` (iii), fixed-distribution interface.
Compactness of the closure of the fixed-p score operators supplies a limiting
Gram factor. This avoids requiring continuity of a chosen polar decomposition. -/
noncomputable section
open MeasureTheory
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {p : ℕ}

def scoreOperators (s : Score μ p) : Set (E p →L[ℝ] E p) :=
  {A | ∃ Φ : UnitDiameterStatistic X (E p), A = scoreOperator s Φ.toFun (Φ.memLp μ 2)}

theorem scoreOperators_closure_isCompact (s : Score μ p) :
    IsCompact (closure (scoreOperators s)) := by
  apply Metric.isCompact_of_isClosed_isBounded isClosed_closure
  apply Bornology.IsBounded.closure
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨scoreNormMean s, ?_⟩
  rintro A ⟨Φ, rfl⟩
  exact scoreOperator_norm_le s Φ

theorem diameterInformationGenerators_eq_gram_image (s : Score μ p) :
    diameterInformationGenerators s = gram '' scoreOperators s := by
  rw [diameterInformationGenerators_fixed_dimension]
  ext J
  constructor
  · rintro ⟨Φ, rfl⟩
    exact ⟨_, ⟨Φ, rfl⟩, rfl⟩
  · rintro ⟨A, ⟨Φ, rfl⟩, rfl⟩
    exact ⟨Φ, rfl⟩

/-- Each point of the closed information region has a limiting fixed-p Gram factor.
The factor need not itself be the operator of one statistic. -/
theorem diameterInformationRegion_eq_gram_image_closure (s : Score μ p) :
    diameterInformationRegion s = gram '' closure (scoreOperators s) := by
  rw [diameterInformationRegion, diameterInformationGenerators_eq_gram_image]
  apply Set.Subset.antisymm
  · apply closure_minimal
    · exact Set.image_mono subset_closure
    · exact ((scoreOperators_closure_isCompact s).image gram_continuous).isClosed
  · exact image_closure_subset_closure_image gram_continuous

/-- Full Loewner downward closure, including singular and zero information. -/
theorem diameterInformationRegion_downward_closed (s : Score μ p)
    {J K : E p →L[ℝ] E p} (hJ : J ∈ diameterInformationRegion s)
    (hK : PositiveSemidefinite K) (hKJ : LoewnerLE K J) :
    K ∈ diameterInformationRegion s := by
  rw [diameterInformationRegion_eq_gram_image_closure] at hJ
  obtain ⟨A, hA, rfl⟩ := hJ
  obtain ⟨B, rfl⟩ := positiveSemidefinite_exists_gram hK
  obtain ⟨T, hT, hcomp⟩ := exists_contraction_of_gram_le A B hKJ
  have hc : Continuous (fun C : E p →L[ℝ] E p => gram (T.comp C)) :=
    gram_continuous.comp (Continuous.clm_comp continuous_const continuous_id)
  have hall : closure (scoreOperators s) ⊆
      {C | gram (T.comp C) ∈ diameterInformationRegion s} := by
    apply closure_minimal
    · rintro C ⟨Φ, rfl⟩
      apply subset_closure
      refine ⟨p, Φ.map T hT, ?_⟩
      change _ = gram (scoreOperator s (fun x => T (Φ.toFun x)) _)
      rw [scoreOperator_map s (Φ.memLp μ 2)]
    · exact (diameterInformationRegion_closed s).preimage hc
  simpa only [Set.mem_ofPred_eq, hcomp] using hall hA

/-- Matrix formulation of `prop:dc-info-prop` (iii). -/
theorem diameterMatrixInformationRegion_downward_closed (s : Score μ p)
    {J K : Matrix (Fin p) (Fin p) ℝ} (hJ : J ∈ diameterMatrixInformationRegion s)
    (hK : K.PosSemidef) (hKJ : (J - K).PosSemidef) :
    K ∈ diameterMatrixInformationRegion s := by
  rw [diameterMatrixInformationRegion_eq_image] at hJ ⊢
  obtain ⟨A, hA, rfl⟩ := hJ
  let B := (operatorMatrix p).symm K
  have hB : PositiveSemidefinite B := (operatorMatrix_posSemidef_iff B).mp (by simpa [B])
  have hBA : LoewnerLE B A := (loewnerLE_iff_matrix B A).mpr (by simpa [B])
  exact ⟨B, diameterInformationRegion_downward_closed s hA hB hBA,
    (operatorMatrix p).apply_symm_apply K⟩

/-- Combined fixed-distribution matrix geometry, `prop:dc-info-prop` (ii)-(iii).
The Fisher positive-definiteness equivalence is not part of this theorem. -/
theorem diameterMatrixInformationRegion_geometry (s : Score μ p) :
    (diameterMatrixInformationRegion s).Nonempty ∧ IsCompact (diameterMatrixInformationRegion s) ∧
    Convex ℝ (diameterMatrixInformationRegion s) ∧
    (∀ J ∈ diameterMatrixInformationRegion s, Matrix.PosSemidef J) ∧
    (∀ J ∈ diameterMatrixInformationRegion s, ∀ K, Matrix.PosSemidef K →
      Matrix.PosSemidef (J - K) → K ∈ diameterMatrixInformationRegion s) :=
  ⟨diameterMatrixInformationRegion_nonempty s, diameterMatrixInformationRegion_isCompact s,
    diameterMatrixInformationRegion_convex s, fun _ h => diameterMatrixInformationRegion_posSemidef s h,
    fun _ h _ hK hKJ => diameterMatrixInformationRegion_downward_closed s h hK hKJ⟩
end FormalDP
end

end
