import FormalDP.Probability.MatrixMoments
import Mathlib.Analysis.Matrix.Normed
import FormalDP.Papers.PreciseEfficiency.Geometry.Diameter.Region
import FormalDP.LinearAlgebra.Variational
import Mathlib.Analysis.Convex.Integral
import Mathlib.Topology.Maps.Proper.Basic
import FormalDP.LinearAlgebra.InverseLoss
import FormalDP.Papers.PreciseEfficiency.Geometry.Stability.RegionContinuity
import FormalDP.Papers.PreciseEfficiency.Geometry.Optimization
import Mathlib.Topology.Order.LiminfLimsup
import FormalDP.Analysis.Asymptotics
import FormalDP.Papers.PreciseEfficiency.Setup.Priors
import FormalDP.Statistics.DQM.Experiments.PointwiseBridge

/-!
# Papers / PreciseEfficiency / LowerBounds / Information / Average

Limits of prior-averaged information turn finite van Trees bounds into asymptotic risk bounds.
-/

section

/-! From finite van Trees inverse bounds to extended asymptotic risk bounds.
Manuscript: the singular-limit step in `subsec:matrix-local-lower`.
Positive regularizations preserve the full extended loss, including infinity. -/
noncomputable section
open Filter
open scoped Topology ENNReal
namespace FormalDP
variable {p : ℕ}

/-- Along a convergent information sequence, the finite inverse bound passes to the full
extended loss at the possibly singular limit. -/
theorem extendedInverseLoss_le_risk_limit {I : Type*} {l : Filter I} [l.NeBot]
    (W : Matrix (Fin p) (Fin p) ℝ) (hW : W.PosSemidef)
    (A : I → Matrix (Fin p) (Fin p) ℝ) {K : Matrix (Fin p) (Fin p) ℝ}
    (hK : K.PosSemidef) (hA : Tendsto A l (𝓝 K))
    (hpos : ∀ᶠ n in l, (A n).PosDef)
    (c : I → ℝ) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hc : Tendsto c l (𝓝 c₀))
    (hcn : ∀ᶠ n in l, 0 ≤ c n) (risk : I → ℝ≥0∞) {L : ℝ≥0∞}
    (hrisk : Tendsto risk l (𝓝 L))
    (hbound : ∀ᶠ n in l, ENNReal.ofReal (c n * finiteInverseLoss W (A n)) ≤ risk n) :
    ENNReal.ofReal c₀ * extendedInverseLoss W K ≤ L := by
  rw [extendedInverseLoss, ENNReal.mul_iSup]
  apply iSup_le
  intro t
  rw [← ENNReal.ofReal_mul hc₀]
  have hwithin : Tendsto A l (𝓝[{J | J.PosSemidef}] K) :=
    tendsto_nhdsWithin_iff.mpr ⟨hA, hpos.mono fun _ h => h.posSemidef⟩
  have ht : Tendsto (fun n => regularizedInverseLoss W (A n) t.val) l
      (𝓝 (regularizedInverseLoss W K t.val)) :=
    ((regularizedInverseLoss_continuousOn W t.property) K hK).tendsto.comp hwithin
  have hlim := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hc.mul ht)
  apply le_of_tendsto_of_tendsto hlim hrisk
  filter_upwards [hpos, hcn, hbound] with n hn hc' hb
  exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (regularizedInverseLoss_le_finite hW hn t.property) hc')).trans hb

/-- Vanishing prior perturbations and compact region matching turn finite inverse bounds
into a liminf bound over the full limiting region. No invertibility of the limit or finite
risk assumption is imposed. -/
theorem localInverseRisk_liminf (W : Matrix (Fin p) (Fin p) ℝ) (hW : W.PosSemidef)
    (S : Set (E p →L[ℝ] E p)) (hS : IsCompact S)
    (hPSD : ∀ K ∈ S, (operatorMatrix p K).PosSemidef)
    (J : ℕ → E p →L[ℝ] E p)
    (hmatch : ∀ ε > 0, ∀ᶠ n in atTop, ∃ K ∈ S, hilbertSchmidtNorm (J n - K) ≤ ε)
    (B : ℕ → Matrix (Fin p) (Fin p) ℝ) (hB : Tendsto B atTop (𝓝 0))
    (hpos : ∀ᶠ n in atTop, (operatorMatrix p (J n) + B n).PosDef)
    (c : ℕ → ℝ) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hc : Tendsto c atTop (𝓝 c₀))
    (hcn : ∀ᶠ n in atTop, 0 ≤ c n) (risk : ℕ → ℝ≥0∞)
    (hbound : ∀ᶠ n in atTop,
      ENNReal.ofReal (c n * finiteInverseLoss W (operatorMatrix p (J n) + B n)) ≤ risk n) :
    ENNReal.ofReal c₀ * (⨅ K : S, extendedInverseLoss W (operatorMatrix p K.val)) ≤
      liminf risk atTop := by
  obtain ⟨a, harisk, ha⟩ := exists_seq_tendsto_liminf (u := risk) (f := atTop)
  have hm : ∀ ε > 0, ∀ᶠ n in atTop, ∃ K ∈ S, hilbertSchmidtNorm (J (a n) - K) ≤ ε :=
    fun ε hε => ha.eventually (hmatch ε hε)
  obtain ⟨K, hK, ψ, hψ, hJK⟩ := exists_subsequence_of_hilbertSchmidt_matching hS (J ∘ a) hm
  have hindex : Tendsto (fun n => a (ψ n)) atTop atTop := ha.comp hψ.tendsto_atTop
  have hA : Tendsto (fun n => operatorMatrix p (J (a (ψ n))) + B (a (ψ n))) atTop
      (𝓝 (operatorMatrix p K)) := by
    convert! (((operatorMatrix p).continuous.tendsto K).comp hJK).add (hB.comp hindex) using 1
    simp
  have hL := extendedInverseLoss_le_risk_limit W hW
    (fun n => operatorMatrix p (J (a (ψ n))) + B (a (ψ n))) (hPSD K hK) hA
    (hindex.eventually hpos) (fun n => c (a (ψ n))) hc₀ (hc.comp hindex)
    (hindex.eventually hcn) (fun n => risk (a (ψ n)))
    (harisk.comp hψ.tendsto_atTop) (hindex.eventually hbound)
  exact (mul_le_mul' le_rfl (iInf_le
    (fun L : S => extendedInverseLoss W (operatorMatrix p L.val)) ⟨K, hK⟩)).trans hL

section InformationConstant
open MeasureTheory
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- The operator-coordinate infimum is exactly the manuscript's matrix-region infimum. -/
theorem diameterInformationRegion_iInf_extendedInverseLoss (s : Score μ p)
    (W : Matrix (Fin p) (Fin p) ℝ) :
    (⨅ K : diameterInformationRegion s, extendedInverseLoss W (operatorMatrix p K.val)) =
      ⨅ K : diameterMatrixInformationRegion s, extendedInverseLoss W K.val := by
  apply le_antisymm
  · apply le_iInf
    intro K
    have hK : K.val ∈ operatorMatrix p '' diameterInformationRegion s :=
      Eq.mp (congrArg (fun S : Set (Matrix (Fin p) (Fin p) ℝ) => K.val ∈ S)
        (diameterMatrixInformationRegion_eq_image s)) K.property
    obtain ⟨J, hJ, he⟩ := hK
    exact (iInf_le (fun L : diameterInformationRegion s => extendedInverseLoss W (operatorMatrix p L.val))
      ⟨J, hJ⟩).trans_eq (congrArg (extendedInverseLoss W) he)
  · apply le_iInf
    intro K
    have hK : operatorMatrix p K.val ∈ diameterMatrixInformationRegion s := by
      rw [diameterMatrixInformationRegion_eq_image]
      exact ⟨K.val, K.property, rfl⟩
    exact iInf_le (fun L : diameterMatrixInformationRegion s => extendedInverseLoss W L.val)
      ⟨operatorMatrix p K.val, hK⟩

/-- The limiting factor one half yields exactly the stated privacy efficiency constant. -/
theorem privateEfficiencyConstant_le_risk_liminf (s : Score μ p)
    (W : Matrix (Fin p) (Fin p) ℝ) (hW : W.PosSemidef)
    (J : ℕ → E p →L[ℝ] E p)
    (hmatch : ∀ ε > 0, ∀ᶠ n in atTop, ∃ K ∈ diameterInformationRegion s,
      hilbertSchmidtNorm (J n - K) ≤ ε)
    (B : ℕ → Matrix (Fin p) (Fin p) ℝ) (hB : Tendsto B atTop (𝓝 0))
    (hpos : ∀ᶠ n in atTop, (operatorMatrix p (J n) + B n).PosDef)
    (c : ℕ → ℝ) (hc : Tendsto c atTop (𝓝 (1 / 2 : ℝ)))
    (hcn : ∀ᶠ n in atTop, 0 ≤ c n) (risk : ℕ → ℝ≥0∞)
    (hbound : ∀ᶠ n in atTop,
      ENNReal.ofReal (c n * finiteInverseLoss W (operatorMatrix p (J n) + B n)) ≤ risk n) :
    privateEfficiencyConstant s W ≤ liminf risk atTop := by
  have h := localInverseRisk_liminf W hW (diameterInformationRegion s) (diameterInformationRegion_isCompact s)
    (fun K hK => (operatorMatrix_posSemidef_iff K).mpr (diameterInformationRegion_positiveSemidefinite s hK))
    J hmatch B hB hpos c (by norm_num) hc hcn risk hbound
  rw [diameterInformationRegion_iInf_extendedInverseLoss] at h
  simpa [privateEfficiencyConstant] using h
end InformationConstant
end FormalDP
end

end

section

/-! Compact matrix-region limits for bounds valid at every fixed tolerance.
The selected tolerance tends to zero; singular information and infinite loss are
handled by the existing extended-inverse limit, without continuity of the inverse. -/
noncomputable section
open Filter
open scoped Topology ENNReal Matrix.Norms.Elementwise
namespace FormalDP
variable {p : ℕ}
local instance : FirstCountableTopology (Matrix (Fin p) (Fin p) ℝ) :=
  inferInstanceAs (FirstCountableTopology (Fin p → Fin p → ℝ))

/-- Arbitrarily accurate finite inverse bounds over a compact region pass to its
full extended-loss infimum, while an additional matrix perturbation vanishes. -/
theorem compact_inverseRisk_liminf
    (W : Matrix (Fin p) (Fin p) ℝ) (hW : W.PosSemidef)
    (S : Set (Matrix (Fin p) (Fin p) ℝ)) (hS : IsCompact S)
    (hPSD : ∀ H ∈ S, H.PosSemidef)
    (B : ℕ → Matrix (Fin p) (Fin p) ℝ) (hB : Tendsto B atTop (𝓝 0))
    (risk : ℕ → ℝ≥0∞)
    (hb : ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop, ∃ H ∈ S,
      (H + e • 1 + B n).PosDef ∧
      ENNReal.ofReal (finiteInverseLoss W (H + e • 1 + B n)) ≤ risk n) :
    (⨅ H : S, extendedInverseLoss W H.val) ≤ liminf risk atTop := by
  classical
  let Q := fun (k n : ℕ) => ∃ H ∈ S,
    (H + ((k : ℝ) + 1)⁻¹ • 1 + B n).PosDef ∧
    ENNReal.ofReal (finiteInverseLoss W (H + ((k : ℝ) + 1)⁻¹ • 1 + B n)) ≤ risk n
  have hQfixed : ∀ k : ℕ, ∀ᶠ n in atTop, Q k n := by
    intro k
    exact hb (((k : ℝ) + 1)⁻¹) (inv_pos.mpr (by positivity))
  obtain ⟨k, hk, hQ⟩ := exists_eventual_diagonal Q hQfixed
  have hex : ∀ n, ∃ H : Matrix (Fin p) (Fin p) ℝ, Q (k n) n →
      H ∈ S ∧ (H + ((k n : ℝ) + 1)⁻¹ • 1 + B n).PosDef ∧
      ENNReal.ofReal (finiteInverseLoss W (H + ((k n : ℝ) + 1)⁻¹ • 1 + B n)) ≤ risk n := by
    intro n
    by_cases hn : Q (k n) n
    · obtain ⟨H, hH⟩ := hn
      exact ⟨H, fun _ => hH⟩
    · exact ⟨0, fun h => (hn h).elim⟩
  choose H hH using hex
  have hchosen := hQ.mono fun n hn => hH n hn
  have he : Tendsto (fun n => ((k n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop.comp hk).atTop_add tendsto_const_nhds)
  obtain ⟨a, harisk, ha⟩ := exists_seq_tendsto_liminf (u := risk) (f := atTop)
  obtain ⟨L, hL, ψ, hψ, hHL⟩ := hS.tendsto_subseq'
    ((ha.eventually (hchosen.mono fun _ hn => hn.1)).frequently)
  have hindex : Tendsto (fun n => a (ψ n)) atTop atTop := ha.comp hψ.tendsto_atTop
  have hA : Tendsto (fun n => H (a (ψ n)) +
      ((k (a (ψ n)) : ℝ) + 1)⁻¹ • 1 + B (a (ψ n))) atTop (𝓝 L) := by
    simpa using (hHL.add ((he.comp hindex).smul_const (1 : Matrix (Fin p) (Fin p) ℝ))).add
      (hB.comp hindex)
  have hlim := extendedInverseLoss_le_risk_limit W hW _ (hPSD L hL) hA
    (hindex.eventually (hchosen.mono fun _ hn => hn.2.1)) (fun _ => 1)
    (by norm_num) tendsto_const_nhds (Eventually.of_forall fun _ => by norm_num)
    (fun n => risk (a (ψ n))) (harisk.comp hψ.tendsto_atTop)
    (by simpa only [one_mul] using
      hindex.eventually (hchosen.mono fun _ hn => hn.2.2))
  exact (iInf_le (fun J : S => extendedInverseLoss W J.val) ⟨L, hL⟩).trans (by simpa using hlim)
end FormalDP
end

end

section

/-! Local information stability through actual prior averages and subsequential limits.
Manuscript: the average privatized information argument in `subsec:matrix-local-lower`.
The information field must belong to the true parameterwise regions; this module does
not assume that its average belongs to the center region. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology NNReal ENNReal
namespace FormalDP
section LocalField
variable {p : ℕ} {T : Type*} [MeasurableSpace T] [PseudoMetricSpace T]
    (R : T → Set (E p →L[ℝ] E p)) (θ₀ : T)
    (hcompact : IsCompact (R θ₀)) (hconv : Convex ℝ (R θ₀))
    (hstability : ∀ ε > 0, ∃ δ > 0, ∀ θ, dist θ θ₀ ≤ δ → ∀ J ∈ R θ,
      ∃ K ∈ R θ₀, hilbertSchmidtNorm (J - K) < ε)
    (π : ℕ → Measure T) [∀ n, IsProbabilityMeasure (π n)]
    (hlocal : ∀ δ > 0, ∀ᶠ n in atTop, ∀ᵐ θ ∂π n, dist θ θ₀ ≤ δ)
    (J : ℕ → T → E p →L[ℝ] E p) (hJ : ∀ n, AEStronglyMeasurable (J n) (π n))
    (hregion : ∀ᶠ n in atTop, ∀ᵐ θ ∂π n, J n θ ∈ R θ)
include hcompact hconv hstability hlocal hJ hregion

/-- Local stability and actual prior concentration give integrable information fields and
uniformly vanishing HS errors for their actual averages. -/
theorem local_averageInformation_eventually_matching :
    ∀ ε > 0, ∀ᶠ n in atTop, Integrable (J n) (π n) ∧
      ∃ K ∈ R θ₀, hilbertSchmidtNorm ((∫ θ, J n θ ∂π n) - K) ≤ ε := by
  intro ε hε
  obtain ⟨δ, hδ, hδmatch⟩ := hstability ε hε
  filter_upwards [hlocal δ hδ, hregion] with n hn hnr
  have hm : ∀ᵐ θ ∂π n, ∃ K ∈ R θ₀, hilbertSchmidtNorm (J n θ - K) ≤ ε := by
    filter_upwards [hn, hnr] with θ hθ hr
    obtain ⟨K, hK, he⟩ := hδmatch θ hθ (J n θ) hr
    exact ⟨K, hK, he.le⟩
  have hi := integrable_of_hilbertSchmidt_matching hcompact (hJ n) hm
  exact ⟨hi, integral_hilbertSchmidt_matching hcompact hconv hi hm⟩

/-- Every convergent subsequence of the actual prior averages has its limit in the center region. -/
theorem local_averageInformation_limit_mem {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {K : E p →L[ℝ] E p}
    (ht : Tendsto (fun n => ∫ θ, J (φ n) θ ∂π (φ n)) atTop (𝓝 K)) : K ∈ R θ₀ := by
  apply mem_of_tendsto_eventually_hilbertSchmidt_matching hcompact ht
  intro ε hε
  exact hφ.tendsto_atTop.eventually
    ((local_averageInformation_eventually_matching R θ₀ hcompact hconv hstability π hlocal
      J hJ hregion ε hε).mono fun _ hn => hn.2)

/-- A convergent subsequence exists, and its limiting information belongs to the center region. -/
theorem local_averageInformation_subsequence :
    ∃ K ∈ R θ₀, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => ∫ θ, J (φ n) θ ∂π (φ n)) atTop (𝓝 K) := by
  apply exists_subsequence_of_hilbertSchmidt_matching hcompact (fun n => ∫ θ, J n θ ∂π n)
  intro ε hε
  exact (local_averageInformation_eventually_matching R θ₀ hcompact hconv hstability π hlocal
    J hJ hregion ε hε).mono fun _ hn => hn.2

end LocalField

section DensityField
variable {p : ℕ} {T X : Type*} [MeasurableSpace T] [PseudoMetricSpace T]
    [MeasurableSpace X] {μ : Measure X}

/-- L1-continuous density scores supply all local matching hypotheses for actual averages. -/
theorem density_local_averageInformation_subsequence
    (f : T → X → ℝ≥0) (hf : ∀ θ, AEMeasurable (f θ) μ)
    [∀ θ, IsProbabilityMeasure (μ.withDensity (fun x => (f θ x : ℝ≥0∞)))]
    (s : ∀ θ, Score (μ.withDensity (fun x => (f θ x : ℝ≥0∞))) p) (θ₀ : T)
    (hc : ContinuousAt (fun θ => (densityWeightedScore_integrable (f θ) (hf θ) (s θ)).toL1
      (densityWeightedScore (f θ) (s θ))) θ₀) (x₀ : X)
    (π : ℕ → Measure T) [∀ n, IsProbabilityMeasure (π n)]
    (hlocal : ∀ δ > 0, ∀ᶠ n in atTop, ∀ᵐ θ ∂π n, dist θ θ₀ ≤ δ)
    (J : ℕ → T → E p →L[ℝ] E p) (hJ : ∀ n, AEStronglyMeasurable (J n) (π n))
    (hregion : ∀ᶠ n in atTop, ∀ᵐ θ ∂π n, J n θ ∈ diameterInformationRegion (s θ)) :
    ∃ K ∈ diameterInformationRegion (s θ₀), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => ∫ θ, J (φ n) θ ∂π (φ n)) atTop (𝓝 K) :=
  local_averageInformation_subsequence (fun θ => diameterInformationRegion (s θ)) θ₀
    (diameterInformationRegion_isCompact _) (diameterInformationRegion_convex _)
    (fun _ hε => density_diameterInformationRegion_closedBall_matching f hf s hc x₀ hε)
    π hlocal J hJ hregion
end DensityField

namespace SmoothPrior
variable {p : ℕ}

/-- The actual parameter law represented by a constructed smooth prior. -/
def law (π : SmoothPrior p) : Measure (E p) :=
  volume.withDensity (fun θ => (π.density θ : ℝ≥0∞))

instance (π : SmoothPrior p) : IsProbabilityMeasure π.law := π.probability

/-- Actual local prior laws concentrate in every fixed neighborhood, including all support edges. -/
theorem localSequence_concentrates (π : SmoothPrior p) (hp : p ≠ 0)
    (hs : ∀ θ ∈ tsupport (fun θ => (π.density θ : ℝ)), ∀ i, |θ i| ≤ 1)
    (θ₀ : E p) (R τ : ℕ → ℝ≥0)
    (hR : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (hτ : Tendsto (fun n => (τ n : ℝ)) atTop atTop)
    (hlocal : Tendsto (fun n => (R n : ℝ) / τ n) atTop (𝓝 0)) :
    ∀ δ > 0, ∀ᶠ n in atTop,
      ∀ᵐ θ ∂(π.localSequence θ₀ R τ n).law, dist θ θ₀ ≤ δ := by
  intro δ hδ
  filter_upwards [π.localSequence_support_window hp hs θ₀ R τ hR hτ,
    localPrior_eventually_positive R τ hR hτ, hlocal.eventually_lt_const hδ] with n hn hpos hsmall
  have hwindow := prior_ae_mem_of_tsupport_subset (π.localSequence θ₀ R τ n).density
    (π.localSequence θ₀ R τ n).measurable hn
  filter_upwards [hwindow] with θ hθ
  rw [dist_eq_norm]
  exact ((localParameterWindow_iff θ₀ (R n) (τ n) hpos.2 θ).mp hθ).trans hsmall.le

/-- Actual constructed local priors average a locally stable information field into sequences
with subsequential limits in the base region. No integrability of the field is assumed. -/
theorem localSequence_averageInformation_subsequence (π : SmoothPrior p) (hp : p ≠ 0)
    (hs : ∀ θ ∈ tsupport (fun θ => (π.density θ : ℝ)), ∀ i, |θ i| ≤ 1)
    (θ₀ : E p) (R τ : ℕ → ℝ≥0)
    (hR : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (hτ : Tendsto (fun n => (τ n : ℝ)) atTop atTop)
    (hlocal : Tendsto (fun n => (R n : ℝ) / τ n) atTop (𝓝 0))
    (S : E p → Set (E p →L[ℝ] E p))
    (hcompact : IsCompact (S θ₀)) (hconv : Convex ℝ (S θ₀))
    (hstability : ∀ ε > 0, ∃ δ > 0, ∀ θ, dist θ θ₀ ≤ δ → ∀ A ∈ S θ,
      ∃ B ∈ S θ₀, hilbertSchmidtNorm (A - B) < ε)
    (J : ℕ → E p → E p →L[ℝ] E p)
    (hJ : ∀ n, AEStronglyMeasurable (J n) (π.localSequence θ₀ R τ n).law)
    (hregion : ∀ᶠ n in atTop, ∀ᵐ θ ∂(π.localSequence θ₀ R τ n).law, J n θ ∈ S θ) :
    ∃ K ∈ S θ₀, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => ∫ θ, J (φ n) θ ∂(π.localSequence θ₀ R τ (φ n)).law) atTop (𝓝 K) :=
  local_averageInformation_subsequence S θ₀ hcompact hconv hstability
    (fun n => (π.localSequence θ₀ R τ n).law)
    (π.localSequence_concentrates hp hs θ₀ R τ hR hτ hlocal) J hJ hregion
end SmoothPrior

section FisherAverage
variable {p : ℕ} {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {ν : Measure Ω}

/-- Matrix coordinates commute with the actual operator-valued integral. -/
theorem operatorMatrix_integral_apply {J : Ω → E p →L[ℝ] E p}
    (hJ : Integrable J ν) (i j : Fin p) :
    operatorMatrix p (∫ θ, J θ ∂ν) i j = ∫ θ, operatorMatrix p (J θ) i j ∂ν := by
  let L : (E p →L[ℝ] E p) →ₗ[ℝ] ℝ := {
    toFun A := operatorMatrix p A i j
    map_add' A B := by simp
    map_smul' c A := by simp }
  exact (L.toContinuousLinearMap.integral_comp_comm hJ).symm

/-- Integrable operator-valued information has an integrable actual matrix trace. -/
theorem integrable_operatorMatrix_trace {J : Ω → E p →L[ℝ] E p} (hJ : Integrable J ν) :
    Integrable (fun θ => Matrix.trace (operatorMatrix p (J θ))) ν := by
  let L : (E p →L[ℝ] E p) →ₗ[ℝ] ℝ :=
    (Matrix.traceLinearMap (n := Fin p) (α := ℝ) (R := ℝ)).comp (operatorMatrix p).toLinearMap
  exact L.toContinuousLinearMap.integrable_comp hJ

/-- A normalized actual Fisher field supplies both the finite average trace needed by van Trees
and the exact matrix normalization needed in its inverse. -/
theorem averageFisherMatrix_of_ae_scaled (K : ProbabilityTheory.Kernel Ω X)
    (s : ∀ θ, Score (K θ) p) {J : Ω → E p →L[ℝ] E p} (hJ : Integrable J ν) (c : ℝ)
    (hscale : ∀ᵐ θ ∂ν, fisherInformation (s θ) = c • J θ) :
    Integrable (fun θ => Matrix.trace (operatorMatrix p (fisherInformation (s θ)))) ν ∧
      averageFisherMatrix K ν s = c • operatorMatrix p (∫ θ, J θ ∂ν) := by
  have hF : Integrable (fun θ => fisherInformation (s θ)) ν :=
    (hJ.smul c).congr (hscale.mono fun _ h => h.symm)
  refine ⟨integrable_operatorMatrix_trace hF, ?_⟩
  ext i j
  change (∫ θ, operatorMatrix p (fisherInformation (s θ)) i j ∂ν) = _
  rw [Matrix.smul_apply, smul_eq_mul, operatorMatrix_integral_apply hJ i j,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hscale] with θ hθ
  simp [hθ]
end FisherAverage
end FormalDP
end

end

section

/-! Shared normalization and actual-prior Fisher identities for Bayes bounds.
Sampling and transition lower bounds use the same extended-risk algebra. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology Matrix.Norms.Elementwise ENNReal
namespace FormalDP
variable {p : ℕ}
local instance bayesInformationContinuousENorm : ContinuousENorm (Matrix (Fin p) (Fin p) ℝ) :=
  SeminormedAddGroup.toESeminormedAddMonoid.toContinuousENorm

/-- A Loewner upper bound on normalized experiment information yields the
normalized finite Bayes bound, with the exact prior information retained. -/
theorem normalized_inverseRisk_of_domination
    (W P I L : Matrix (Fin p) (Fin p) ℝ) (hW : W.PosSemidef)
    (hA : (P + I).PosDef) {c : ℝ} (hc : 0 < c)
    (hd : (L - c⁻¹ • I).PosSemidef) (risk : ℝ≥0∞)
    (hb : ENNReal.ofReal (finiteInverseLoss W (P + I)) ≤ risk) :
    (L + c⁻¹ • P).PosDef ∧
    ENNReal.ofReal (finiteInverseLoss W (L + c⁻¹ • P)) ≤ ENNReal.ofReal c * risk := by
  have hbase := hA.smul (inv_pos.mpr hc)
  have hdiff : (L + c⁻¹ • P - c⁻¹ • (P + I)).PosSemidef := by
    convert hd using 1
    rw [smul_add]
    abel
  have hB : (L + c⁻¹ • P).PosDef := by
    convert hbase.add_posSemidef hdiff using 1
    abel
  refine ⟨hB, ?_⟩
  calc
    _ ≤ ENNReal.ofReal (finiteInverseLoss W (c⁻¹ • (P + I))) :=
      ENNReal.ofReal_le_ofReal (finiteInverseLoss_antitone hW hbase hB hdiff)
    _ = ENNReal.ofReal c * ENNReal.ofReal (finiteInverseLoss W (P + I)) := by
      rw [finiteInverseLoss_smul_information W hA (inv_pos.mpr hc), inv_inv,
        ENNReal.ofReal_mul hc.le]
    _ ≤ _ := mul_le_mul' le_rfl hb

namespace DQMDensityModel
variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {U : Set (E p)}

/-- Retraction of a prior to the parameter domain preserves its actual Fisher
average. No support or joint score assumption is needed for this integral identity. -/
theorem retractedPrior_averageFisher (A : DQMDensityModel ν U) (θ₀ : U)
    (π : Measure (E p))
    (hI : Integrable (fun θ => operatorMatrix p (fisherInformation (A.score θ)))
      (π.map (domainRetraction U θ₀))) :
    Integrable (fun θ => Matrix.trace (operatorMatrix p
      (fisherInformation (A.extendedScore θ₀ θ)))) π ∧
    averageFisherMatrix (A.extendedKernel θ₀) π (A.extendedScore θ₀) =
      ∫ θ, operatorMatrix p (fisherInformation (A.score θ))
        ∂π.map (domainRetraction U θ₀) := by
  have hm := domainRetraction_measurable A.open_domain.measurableSet θ₀
  have hF : Integrable (fun θ => operatorMatrix p (fisherInformation (A.extendedScore θ₀ θ))) π :=
    (integrable_map_measure hI.aestronglyMeasurable hm.aemeasurable).mp hI
  have hJ : Integrable (fun θ => fisherInformation (A.extendedScore θ₀ θ)) π := by
    exact ((operatorMatrix p).symm.toContinuousLinearMap.integrable_comp hF).congr
      (Eventually.of_forall fun θ => (operatorMatrix p).symm_apply_apply _)
  have ha := averageFisherMatrix_of_ae_scaled (A.extendedKernel θ₀)
    (A.extendedScore θ₀) hJ 1 (Eventually.of_forall fun _ => (one_smul ℝ _).symm)
  refine ⟨ha.1, ?_⟩
  rw [ha.2, one_smul, integral_map hm.aemeasurable hI.aestronglyMeasurable]
  exact ((operatorMatrix p).toContinuousLinearMap.integral_comp_comm hJ).symm

end DQMDensityModel
end FormalDP
end

end
