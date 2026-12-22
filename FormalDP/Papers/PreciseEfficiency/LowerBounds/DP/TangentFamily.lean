import FormalDP.Papers.PreciseEfficiency.LowerBounds.DP.TangentMinimax

/-! Finite tangent families, profile bridges and common-risk envelopes. -/

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal RealInnerProductSpace Topology

namespace FormalDP
namespace CentralL1DensityModel

/- A finite tangent family can now be assembled on the same original
parameter-domain minimax problem.  This is the finite-dimensional step before
any separability or full tangent-space argument. -/
theorem approxDPMinimaxRisk_liminf_ge_finset_centralL1_tangent_pairs_full
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℕ} {U : Set (E p)} {ι : Type*}
    (M : CentralL1DensityModel μ U)
    (I : Finset ι) (hI : I.Nonempty) (h : ι → E p)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (ε δ : ℕ → ℝ) (t : ℕ → ℝ) (d : ι → ℕ → ℝ)
    (T : ℕ → Set U) (κ₀ : ℝ) (d₀ : ι → ℝ) (S : ι → ℝ≥0∞)
    (ht : Tendsto t atTop (𝓝[≠] (0 : ℝ)))
    (ha : ∀ i ∈ I, ∀ᶠ n in atTop,
      localParameterLine ⟨M.center, M.center_mem⟩ (h i) (t n) ∈ T n)
    (hb : ∀ᶠ n in atTop,
      (⟨M.center, M.center_mem⟩ : U) ∈ T n)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hd : ∀ i ∈ I, ∀ n, 0 ≤ d i n)
    (hκ₀ : 0 < κ₀)
    (hκ : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ₀))
    (hκne : ∀ᶠ n in atTop, dpKappa (ε n) (δ n) ≠ 0)
    (hdlim : ∀ i ∈ I, Tendsto (d i) atTop (𝓝 (d₀ i)))
    (hTV : ∀ i ∈ I, ∀ᶠ n in atTop,
      (probabilityTV (M.localLineLaw (h i) (t n)) M.centerLaw).toReal =
        d i n / dpTau n (ε n) (δ n))
    (hS : ∀ i ∈ I, S i ≠ ∞)
    (hsep : ∀ i ∈ I, Tendsto (fun n =>
      ENNReal.ofReal (dpSigmaSq n (ε n) (δ n)) *
        ENNReal.ofReal (t n ^ 2 * (⟪h i, W (h i)⟫ / 8))) atTop (𝓝 (S i))) :
    I.sup' hI (fun i => S i *
      (1 - ENNReal.ofReal (dpProfilePhi κ₀ (d₀ i)))) ≤
      liminf (fun n => ENNReal.ofReal (dpSigmaSq n (ε n) (δ n)) *
        approxDPMinimaxRisk M.modelLaw (fun θ : U => θ.val) n
          (ε n) (δ n) W (T n)) atTop := by
  apply Finset.sup'_le hI
  intro i hi
  exact approxDPMinimaxRisk_liminf_ge_centralL1_tangent_pair_full
    M (h i) W hW ε δ t (d i) T κ₀ (d₀ i) (S i) ht
    (ha i hi) hb hε hδ (hd i hi) hκ₀ hκ hκne (hdlim i hi)
    (hTV i hi) (hS i hi) (hsep i hi)

/- The finite tangent-family wrapper at the zero-share endpoint.  The budget
and window are shared across directions, while the TV coordinates and
separations remain direction-specific. -/
theorem approxDPMinimaxRisk_liminf_ge_finset_centralL1_tangent_pairs_full_zero_share
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℕ} {U : Set (E p)} {ι : Type*}
    (M : CentralL1DensityModel μ U)
    (I : Finset ι) (hI : I.Nonempty) (h : ι → E p)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (ε δ : ℕ → ℝ) (t : ℕ → ℝ) (d : ι → ℕ → ℝ)
    (T : ℕ → Set U) (d₀ : ι → ℝ) (S : ι → ℝ≥0∞)
    (ht : Tendsto t atTop (𝓝[≠] (0 : ℝ)))
    (ha : ∀ i ∈ I, ∀ᶠ n in atTop,
      localParameterLine ⟨M.center, M.center_mem⟩ (h i) (t n) ∈ T n)
    (hb : ∀ᶠ n in atTop,
      (⟨M.center, M.center_mem⟩ : U) ∈ T n)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hd : ∀ i ∈ I, ∀ n, 0 ≤ d i n)
    (hκ : ∀ᶠ n in atTop, dpKappa (ε n) (δ n) = 0)
    (hγne : ∀ᶠ n in atTop, dpGamma (ε n) (δ n) ≠ 0)
    (hdlim : ∀ i ∈ I, Tendsto (d i) atTop (𝓝 (d₀ i)))
    (hTV : ∀ i ∈ I, ∀ᶠ n in atTop,
      (probabilityTV (M.localLineLaw (h i) (t n)) M.centerLaw).toReal =
        d i n / dpTau n (ε n) (δ n))
    (hS : ∀ i ∈ I, S i ≠ ∞)
    (hsep : ∀ i ∈ I, Tendsto (fun n =>
      ENNReal.ofReal (dpSigmaSq n (ε n) (δ n)) *
        ENNReal.ofReal (t n ^ 2 * (⟪h i, W (h i)⟫ / 8))) atTop (𝓝 (S i))) :
    I.sup' hI (fun i => S i *
      (1 - ENNReal.ofReal (dpProfilePhi 0 (d₀ i)))) ≤
      liminf (fun n => ENNReal.ofReal (dpSigmaSq n (ε n) (δ n)) *
        approxDPMinimaxRisk M.modelLaw (fun θ : U => θ.val) n
          (ε n) (δ n) W (T n)) atTop := by
  apply Finset.sup'_le hI
  intro i hi
  exact approxDPMinimaxRisk_liminf_ge_centralL1_tangent_pair_full_zero_share
    M (h i) W hW ε δ t (d i) T (d₀ i) (S i) ht
    (ha i hi) hb hε hδ (hd i hi) hκ hγne (hdlim i hi)
    (hTV i hi) (hS i hi) (hsep i hi)

/-! ### Direction-wise local scales and losses -/

/- A finite central tangent family need not use one common local scale or one
loss weight.  This wrapper keeps the budget and ambient window common, while
retaining the direction-wise local alternatives and the corresponding full
model minimax risks.  It is a finite-family statement only: no infinite
uniformity, compactness, or full tangent-space profile construction is used. -/
theorem approxDPMinimaxRisk_liminf_ge_finset_centralL1_tangent_pairs_full_family
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℕ} {U : Set (E p)} {ι : Type*}
    (M : CentralL1DensityModel μ U)
    (I : Finset ι) (hI : I.Nonempty) (h : ι → E p)
    (W : ι → E p →L[ℝ] E p)
    (hW : ∀ i ∈ I, PositiveSemidefinite (W i))
    (ε δ : ℕ → ℝ) (t : ι → ℕ → ℝ) (d : ι → ℕ → ℝ)
    (T : ℕ → Set U) (κ₀ : ℝ) (d₀ : ι → ℝ) (S : ι → ℝ≥0∞)
    (ht : ∀ i ∈ I, Tendsto (t i) atTop (𝓝[≠] (0 : ℝ)))
    (ha : ∀ i ∈ I, ∀ᶠ n in atTop,
      localParameterLine ⟨M.center, M.center_mem⟩ (h i) (t i n) ∈ T n)
    (hb : ∀ᶠ n in atTop,
      (⟨M.center, M.center_mem⟩ : U) ∈ T n)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hd : ∀ i ∈ I, ∀ n, 0 ≤ d i n)
    (hκ₀ : 0 < κ₀)
    (hκ : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ₀))
    (hκne : ∀ᶠ n in atTop, dpKappa (ε n) (δ n) ≠ 0)
    (hdlim : ∀ i ∈ I, Tendsto (d i) atTop (𝓝 (d₀ i)))
    (hTV : ∀ i ∈ I, ∀ᶠ n in atTop,
      (probabilityTV (M.localLineLaw (h i) (t i n)) M.centerLaw).toReal =
        d i n / dpTau n (ε n) (δ n))
    (hS : ∀ i ∈ I, S i ≠ ∞)
    (hsep : ∀ i ∈ I, Tendsto (fun n =>
      ENNReal.ofReal (dpSigmaSq n (ε n) (δ n)) *
        ENNReal.ofReal ((t i n) ^ 2 * (⟪h i, (W i) (h i)⟫ / 8))) atTop (𝓝 (S i))) :
    I.sup' hI (fun i => S i *
      (1 - ENNReal.ofReal (dpProfilePhi κ₀ (d₀ i)))) ≤
      I.sup' hI (fun i => liminf (fun n =>
        ENNReal.ofReal (dpSigmaSq n (ε n) (δ n)) *
          approxDPMinimaxRisk M.modelLaw (fun θ : U => θ.val) n
            (ε n) (δ n) (W i) (T n)) atTop) := by
  apply Finset.sup'_le hI
  intro i hi
  exact (approxDPMinimaxRisk_liminf_ge_centralL1_tangent_pair_full
    M (h i) (W i) (hW i hi) ε δ (t i) (d i) T κ₀ (d₀ i) (S i)
    (ht i hi) (ha i hi) hb hε hδ (hd i hi) hκ₀ hκ hκne
    (hdlim i hi) (hTV i hi) (hS i hi) (hsep i hi)).trans
    (Finset.le_sup' (fun j => liminf (fun n =>
      ENNReal.ofReal (dpSigmaSq n (ε n) (δ n)) *
        approxDPMinimaxRisk M.modelLaw (fun θ : U => θ.val) n
          (ε n) (δ n) (W j) (T n)) atTop) hi)

/- The same direction-wise wrapper at the zero-share endpoint.  The endpoint
conditions remain explicit, including eventual nonzero record scale. -/
theorem approxDPMinimaxRisk_liminf_ge_finset_centralL1_tangent_pairs_full_family_zero_share
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℕ} {U : Set (E p)} {ι : Type*}
    (M : CentralL1DensityModel μ U)
    (I : Finset ι) (hI : I.Nonempty) (h : ι → E p)
    (W : ι → E p →L[ℝ] E p)
    (hW : ∀ i ∈ I, PositiveSemidefinite (W i))
    (ε δ : ℕ → ℝ) (t : ι → ℕ → ℝ) (d : ι → ℕ → ℝ)
    (T : ℕ → Set U) (d₀ : ι → ℝ) (S : ι → ℝ≥0∞)
    (ht : ∀ i ∈ I, Tendsto (t i) atTop (𝓝[≠] (0 : ℝ)))
    (ha : ∀ i ∈ I, ∀ᶠ n in atTop,
      localParameterLine ⟨M.center, M.center_mem⟩ (h i) (t i n) ∈ T n)
    (hb : ∀ᶠ n in atTop,
      (⟨M.center, M.center_mem⟩ : U) ∈ T n)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hd : ∀ i ∈ I, ∀ n, 0 ≤ d i n)
    (hκ : ∀ᶠ n in atTop, dpKappa (ε n) (δ n) = 0)
    (hγne : ∀ᶠ n in atTop, dpGamma (ε n) (δ n) ≠ 0)
    (hdlim : ∀ i ∈ I, Tendsto (d i) atTop (𝓝 (d₀ i)))
    (hTV : ∀ i ∈ I, ∀ᶠ n in atTop,
      (probabilityTV (M.localLineLaw (h i) (t i n)) M.centerLaw).toReal =
        d i n / dpTau n (ε n) (δ n))
    (hS : ∀ i ∈ I, S i ≠ ∞)
    (hsep : ∀ i ∈ I, Tendsto (fun n =>
      ENNReal.ofReal (dpSigmaSq n (ε n) (δ n)) *
        ENNReal.ofReal ((t i n) ^ 2 * (⟪h i, (W i) (h i)⟫ / 8))) atTop (𝓝 (S i))) :
    I.sup' hI (fun i => S i *
      (1 - ENNReal.ofReal (dpProfilePhi 0 (d₀ i)))) ≤
      I.sup' hI (fun i => liminf (fun n =>
        ENNReal.ofReal (dpSigmaSq n (ε n) (δ n)) *
          approxDPMinimaxRisk M.modelLaw (fun θ : U => θ.val) n
            (ε n) (δ n) (W i) (T n)) atTop) := by
  apply Finset.sup'_le hI
  intro i hi
  exact (approxDPMinimaxRisk_liminf_ge_centralL1_tangent_pair_full_zero_share
    M (h i) (W i) (hW i hi) ε δ (t i) (d i) T (d₀ i) (S i)
    (ht i hi) (ha i hi) hb hε hδ (hd i hi) hκ hγne (hdlim i hi)
    (hTV i hi) (hS i hi) (hsep i hi)).trans
    (Finset.le_sup' (fun j => liminf (fun n =>
      ENNReal.ofReal (dpSigmaSq n (ε n) (δ n)) *
        approxDPMinimaxRisk M.modelLaw (fun θ : U => θ.val) n
          (ε n) (δ n) (W j) (T n)) atTop) hi)

/-! ### Finite central tangent families through profile bridges -/

/- A profile sequence can be supplied separately for each member of a finite
central tangent family.  This adapter applies the existing profile-pair
sequence theorem direction by direction and then takes the finite supremum.
The profile kernels and their risk bridges remain explicit inputs; in
particular, this theorem does not construct an ambient profile kernel from a
DP mechanism. -/
theorem approxDPMinimaxRisk_liminf_ge_finset_centralL1_profilePair_sequences_full
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℕ} {U : Set (E p)} {ι : Type*}
    (M : CentralL1DensityModel μ U)
    (I : Finset ι) (hI : I.Nonempty) (h : ι → E p)
    (W : ι → E p →L[ℝ] E p)
    (hW : ∀ i ∈ I, PositiveSemidefinite (W i))
    (ε δ : ℕ → ℝ) (t : ι → ℕ → ℝ) (T : ℕ → Set U)
    (κ : ℝ) (C : ι → ℝ≥0∞)
    (htarget : ∀ i ∈ I, ∀ᶠ n in atTop,
      localParameterLine ⟨M.center, M.center_mem⟩ (h i) (t i n) ∈ T n)
    (hcenter : ∀ᶠ n in atTop,
      (⟨M.center, M.center_mem⟩ : U) ∈ T n)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (profile : ι → ∀ n (K : EstimatorKernel X n p),
      IsApproxDP K (ε n) (δ n) → ProfileKernel κ (E p) (E p))
    (hRiskTarget : ∀ i n (K : EstimatorKernel X n p)
      (hK : IsApproxDP K (ε n) (δ n)),
      profileRisk (profile i n K hK)
          (Measure.dirac
            ((localParameterLine ⟨M.center, M.center_mem⟩ (h i) (t i n)).val))
          (fun z => quadraticLoss (W i)
            ((localParameterLine ⟨M.center, M.center_mem⟩ (h i) (t i n)).val) z) ≤
        quadraticRisk K
          (iidLaw (M.modelLaw
            (localParameterLine ⟨M.center, M.center_mem⟩ (h i) (t i n))) n)
          (W i)
          ((localParameterLine ⟨M.center, M.center_mem⟩ (h i) (t i n)).val))
    (hRiskCenter : ∀ i n (K : EstimatorKernel X n p)
      (hK : IsApproxDP K (ε n) (δ n)),
      profileRisk (profile i n K hK)
          (Measure.dirac M.center)
          (fun z => quadraticLoss (W i) M.center z) ≤
        quadraticRisk K
          (iidLaw (M.modelLaw (⟨M.center, M.center_mem⟩ : U)) n)
          (W i) M.center)
    (hpair : ∀ i ∈ I, Tendsto (fun n =>
      ENNReal.ofReal (dpSigmaSq n (ε n) (δ n)) *
        (ENNReal.ofReal (⟪
          (localParameterLine ⟨M.center, M.center_mem⟩ (h i) (t i n)).val -
            (⟨M.center, M.center_mem⟩ : U).val,
          (W i) ((localParameterLine
            ⟨M.center, M.center_mem⟩ (h i) (t i n)).val - M.center)⟫ / 8) *
          (1 - ENNReal.ofReal (dpProfileOmega κ (dist
            (localParameterLine ⟨M.center, M.center_mem⟩ (h i) (t i n)).val
            M.center))))) atTop (𝓝 (C i))) :
    I.sup' hI C ≤
      I.sup' hI (fun i => liminf (fun n =>
        ENNReal.ofReal (dpSigmaSq n (ε n) (δ n)) *
          approxDPMinimaxRisk M.modelLaw (fun θ : U => θ.val) n
            (ε n) (δ n) (W i) (T n)) atTop) := by
  apply Finset.sup'_le hI
  intro i hi
  exact (approxDPMinimaxRisk_liminf_ge_profilePair_sequence
    (P := M.modelLaw) (target := fun θ : U => θ.val) (W := W i)
    (hW i hi) ε δ
    (fun n => localParameterLine ⟨M.center, M.center_mem⟩ (h i) (t i n))
    (fun _ => (⟨M.center, M.center_mem⟩ : U)) T
    (htarget i hi) hcenter hκ hκ1
    (fun n K hK => profile i n K hK)
    (fun n K hK => hRiskTarget i n K hK)
    (fun n K hK => hRiskCenter i n K hK)
    (hpair i hi)).trans
    (Finset.le_sup' (fun j => liminf (fun n =>
      ENNReal.ofReal (dpSigmaSq n (ε n) (δ n)) *
        approxDPMinimaxRisk M.modelLaw (fun θ : U => θ.val) n
          (ε n) (δ n) (W j) (T n)) atTop) hi)

/-! ### Finite supplied profile-Bayes envelopes -/

/- A finite collection of supplied profile-Bayes certificates can be passed
to the full parameter-domain approximate-DP minimax problem.  The prior and
profile may depend on the finite-family index, while the model, budget,
window, and loss are common.  The profile Bayes inequality and its risk bridge
are hypotheses: this adapter does not construct a profile from a mechanism or
identify the finite family with the full tangent space. -/
theorem approxDPMinimaxRisk_liminf_ge_finset_centralL1_profile_bayes_sequences_full
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℕ} {U : Set (E p)} {ι : Type*}
    (M : CentralL1DensityModel μ U)
    (I : Finset ι) (hI : I.Nonempty)
    (W : E p →L[ℝ] E p)
    (ε δ : ℕ → ℝ) (T : ℕ → Set U)
    (π : ι → ℕ → Measure U) [∀ i n, IsProbabilityMeasure (π i n)]
    (C : ι → ℝ≥0∞)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hT : ∀ i ∈ I, ∀ᶠ n in atTop, ∀ᵐ θ ∂π i n, θ ∈ T n)
    {κ : ℝ}
    (profile : ι → ∀ n, {K : EstimatorKernel X n p //
      IsApproxDP K (ε n) (δ n)} → ProfileKernel κ (E p) (E p))
    (hProfileBayes : ∀ i ∈ I, ∀ K : ∀ n,
      {K : EstimatorKernel X n p // IsApproxDP K (ε n) (δ n)},
      C i ≤ liminf (fun n => ENNReal.ofReal (dpSigmaSq n (ε n) (δ n)) *
        ∫⁻ θ, profileRisk (profile i n (K n)) (Measure.dirac θ.val)
          (fun z => quadraticLoss W θ.val z) ∂π i n) atTop)
    (hRiskBridge : ∀ i ∈ I, ∀ K : ∀ n,
      {K : EstimatorKernel X n p // IsApproxDP K (ε n) (δ n)}, ∀ n (θ : U),
      profileRisk (profile i n (K n)) (Measure.dirac θ.val)
          (fun z => quadraticLoss W θ.val z) ≤
        iidQuadraticRisk M.modelLaw (fun θ : U => θ.val) (K n).val W θ) :
    I.sup' hI C ≤
      liminf (fun n => ENNReal.ofReal (dpSigmaSq n (ε n) (δ n)) *
        approxDPMinimaxRisk M.modelLaw (fun θ : U => θ.val) n
          (ε n) (δ n) W (T n)) atTop := by
  apply Finset.sup'_le hI
  intro i hi
  apply approxDPMinimax_liminf_of_bayes_sequences
    (P := M.modelLaw) (target := fun θ : U => θ.val)
    ε δ hε hδ W T (fun n => dpSigmaSq n (ε n) (δ n)) (π i)
    (hT i hi) (C i)
  intro K
  apply (hProfileBayes i hi K).trans
  apply liminf_le_liminf _ (by isBoundedDefault) (by isBoundedDefault)
  filter_upwards [] with n
  have hintegral :
      (∫⁻ θ, profileRisk (profile i n (K n)) (Measure.dirac θ.val)
          (fun z => quadraticLoss W θ.val z) ∂π i n) ≤
        ∫⁻ θ, iidQuadraticRisk M.modelLaw (fun θ : U => θ.val)
          (K n).val W θ ∂π i n := by
    exact lintegral_mono (fun θ => hRiskBridge i hi K n θ)
  exact mul_le_mul_right hintegral
    (ENNReal.ofReal (dpSigmaSq n (ε n) (δ n)))

/- The indexed version allows each finite tangent direction to carry its own
window and PSD loss.  This is useful when local tangent neighborhoods are
chosen separately; the resulting envelope is the finite supremum of the
corresponding full-model minimax liminfs. -/
theorem approxDPMinimaxRisk_liminf_ge_finset_centralL1_profile_bayes_sequences_full_indexed
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℕ} {U : Set (E p)} {ι : Type*}
    (M : CentralL1DensityModel μ U)
    (I : Finset ι) (hI : I.Nonempty)
    (W : ι → E p →L[ℝ] E p)
    (ε δ : ℕ → ℝ) (T : ι → ℕ → Set U)
    (π : ι → ℕ → Measure U) [∀ i n, IsProbabilityMeasure (π i n)]
    (C : ι → ℝ≥0∞)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hT : ∀ i ∈ I, ∀ᶠ n in atTop, ∀ᵐ θ ∂π i n, θ ∈ T i n)
    {κ : ℝ}
    (profile : ι → ∀ n, {K : EstimatorKernel X n p //
      IsApproxDP K (ε n) (δ n)} → ProfileKernel κ (E p) (E p))
    (hProfileBayes : ∀ i ∈ I, ∀ K : ∀ n,
      {K : EstimatorKernel X n p // IsApproxDP K (ε n) (δ n)},
      C i ≤ liminf (fun n => ENNReal.ofReal (dpSigmaSq n (ε n) (δ n)) *
        ∫⁻ θ, profileRisk (profile i n (K n)) (Measure.dirac θ.val)
          (fun z => quadraticLoss (W i) θ.val z) ∂π i n) atTop)
    (hRiskBridge : ∀ i ∈ I, ∀ K : ∀ n,
      {K : EstimatorKernel X n p // IsApproxDP K (ε n) (δ n)}, ∀ n (θ : U),
      profileRisk (profile i n (K n)) (Measure.dirac θ.val)
          (fun z => quadraticLoss (W i) θ.val z) ≤
        iidQuadraticRisk M.modelLaw (fun θ : U => θ.val) (K n).val
          (W i) θ) :
    I.sup' hI C ≤
      I.sup' hI (fun i => liminf (fun n =>
        ENNReal.ofReal (dpSigmaSq n (ε n) (δ n)) *
          approxDPMinimaxRisk M.modelLaw (fun θ : U => θ.val) n
            (ε n) (δ n) (W i) (T i n)) atTop) := by
  apply Finset.sup'_le hI
  intro i hi
  exact (approxDPMinimax_liminf_of_bayes_sequences
    (P := M.modelLaw) (target := fun θ : U => θ.val)
    ε δ hε hδ (W i) (fun n => T i n)
    (fun n => dpSigmaSq n (ε n) (δ n)) (π i)
    (hT i hi) (C i)
    (fun K => by
      apply (hProfileBayes i hi K).trans
      apply liminf_le_liminf _ (by isBoundedDefault) (by isBoundedDefault)
      filter_upwards [] with n
      have hintegral :
          (∫⁻ θ, profileRisk (profile i n (K n)) (Measure.dirac θ.val)
              (fun z => quadraticLoss (W i) θ.val z) ∂π i n) ≤
            ∫⁻ θ, iidQuadraticRisk M.modelLaw (fun θ : U => θ.val)
              (K n).val (W i) θ ∂π i n := by
        exact lintegral_mono (fun θ => hRiskBridge i hi K n θ)
      exact mul_le_mul_right hintegral
        (ENNReal.ofReal (dpSigmaSq n (ε n) (δ n))))).trans
    (Finset.le_sup' (fun j => liminf (fun n =>
      ENNReal.ofReal (dpSigmaSq n (ε n) (δ n)) *
        approxDPMinimaxRisk M.modelLaw (fun θ : U => θ.val) n
          (ε n) (δ n) (W j) (T j n)) atTop) hi)

/-! ### Common-risk envelope for direction-wise pair sequences -/

/- When the loss and ambient window are common, direction-wise local scales
still give one common full-model minimax lower bound.  This is stronger than
taking a supremum of separate direction-wise minimax values. -/
theorem approxDPMinimaxRisk_liminf_ge_finset_centralL1_tangent_pairs_full_family_common
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℕ} {U : Set (E p)} {ι : Type*}
    (M : CentralL1DensityModel μ U)
    (I : Finset ι) (hI : I.Nonempty) (h : ι → E p)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (ε δ : ℕ → ℝ) (t : ι → ℕ → ℝ) (d : ι → ℕ → ℝ)
    (T : ℕ → Set U) (κ₀ : ℝ) (d₀ : ι → ℝ) (S : ι → ℝ≥0∞)
    (ht : ∀ i ∈ I, Tendsto (t i) atTop (𝓝[≠] (0 : ℝ)))
    (ha : ∀ i ∈ I, ∀ᶠ n in atTop,
      localParameterLine ⟨M.center, M.center_mem⟩ (h i) (t i n) ∈ T n)
    (hb : ∀ᶠ n in atTop,
      (⟨M.center, M.center_mem⟩ : U) ∈ T n)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hd : ∀ i ∈ I, ∀ n, 0 ≤ d i n)
    (hκ₀ : 0 < κ₀)
    (hκ : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ₀))
    (hκne : ∀ᶠ n in atTop, dpKappa (ε n) (δ n) ≠ 0)
    (hdlim : ∀ i ∈ I, Tendsto (d i) atTop (𝓝 (d₀ i)))
    (hTV : ∀ i ∈ I, ∀ᶠ n in atTop,
      (probabilityTV (M.localLineLaw (h i) (t i n)) M.centerLaw).toReal =
        d i n / dpTau n (ε n) (δ n))
    (hS : ∀ i ∈ I, S i ≠ ∞)
    (hsep : ∀ i ∈ I, Tendsto (fun n =>
      ENNReal.ofReal (dpSigmaSq n (ε n) (δ n)) *
        ENNReal.ofReal ((t i n) ^ 2 * (⟪h i, W (h i)⟫ / 8))) atTop (𝓝 (S i))) :
    I.sup' hI (fun i => S i *
      (1 - ENNReal.ofReal (dpProfilePhi κ₀ (d₀ i)))) ≤
      liminf (fun n => ENNReal.ofReal (dpSigmaSq n (ε n) (δ n)) *
        approxDPMinimaxRisk M.modelLaw (fun θ : U => θ.val) n
          (ε n) (δ n) W (T n)) atTop := by
  apply Finset.sup'_le hI
  intro i hi
  exact approxDPMinimaxRisk_liminf_ge_centralL1_tangent_pair_full
    M (h i) W hW ε δ (t i) (d i) T κ₀ (d₀ i) (S i)
    (ht i hi) (ha i hi) hb hε hδ (hd i hi) hκ₀ hκ hκne
    (hdlim i hi) (hTV i hi) (hS i hi) (hsep i hi)

/- The common-risk envelope at the zero-share endpoint. -/
theorem approxDPMinimaxRisk_liminf_ge_finset_centralL1_tangent_pairs_full_family_common_zero_share
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℕ} {U : Set (E p)} {ι : Type*}
    (M : CentralL1DensityModel μ U)
    (I : Finset ι) (hI : I.Nonempty) (h : ι → E p)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (ε δ : ℕ → ℝ) (t : ι → ℕ → ℝ) (d : ι → ℕ → ℝ)
    (T : ℕ → Set U) (d₀ : ι → ℝ) (S : ι → ℝ≥0∞)
    (ht : ∀ i ∈ I, Tendsto (t i) atTop (𝓝[≠] (0 : ℝ)))
    (ha : ∀ i ∈ I, ∀ᶠ n in atTop,
      localParameterLine ⟨M.center, M.center_mem⟩ (h i) (t i n) ∈ T n)
    (hb : ∀ᶠ n in atTop,
      (⟨M.center, M.center_mem⟩ : U) ∈ T n)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hd : ∀ i ∈ I, ∀ n, 0 ≤ d i n)
    (hκ : ∀ᶠ n in atTop, dpKappa (ε n) (δ n) = 0)
    (hγne : ∀ᶠ n in atTop, dpGamma (ε n) (δ n) ≠ 0)
    (hdlim : ∀ i ∈ I, Tendsto (d i) atTop (𝓝 (d₀ i)))
    (hTV : ∀ i ∈ I, ∀ᶠ n in atTop,
      (probabilityTV (M.localLineLaw (h i) (t i n)) M.centerLaw).toReal =
        d i n / dpTau n (ε n) (δ n))
    (hS : ∀ i ∈ I, S i ≠ ∞)
    (hsep : ∀ i ∈ I, Tendsto (fun n =>
      ENNReal.ofReal (dpSigmaSq n (ε n) (δ n)) *
        ENNReal.ofReal ((t i n) ^ 2 * (⟪h i, W (h i)⟫ / 8))) atTop (𝓝 (S i))) :
    I.sup' hI (fun i => S i *
      (1 - ENNReal.ofReal (dpProfilePhi 0 (d₀ i)))) ≤
      liminf (fun n => ENNReal.ofReal (dpSigmaSq n (ε n) (δ n)) *
        approxDPMinimaxRisk M.modelLaw (fun θ : U => θ.val) n
          (ε n) (δ n) W (T n)) atTop := by
  apply Finset.sup'_le hI
  intro i hi
  exact approxDPMinimaxRisk_liminf_ge_centralL1_tangent_pair_full_zero_share
    M (h i) W hW ε δ (t i) (d i) T (d₀ i) (S i)
    (ht i hi) (ha i hi) hb hε hδ (hd i hi) hκ hγne (hdlim i hi)
    (hTV i hi) (hS i hi) (hsep i hi)

/-! ### Finite tangent-family assembly -/

/-- A finite collection of central `L¹` tangent directions gives a finite
supremum of the corresponding moving-window minimax lower bounds.  Each
direction may have its own TV coordinate limit `d₀ i` and scaled separation
`S i`, while the budget, local scale, reference model, weight, and ambient
window are shared.  The conclusion keeps the line-restricted minimax
problems separate; an additional comparison with a common full-model risk is
therefore still an explicit later step. -/
theorem approxDPMinimaxRisk_liminf_ge_finset_centralL1_tangent_pairs
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℕ} {U : Set (E p)} {ι : Type*}
    (M : CentralL1DensityModel μ U)
    (I : Finset ι) (hI : I.Nonempty) (h : ι → E p)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (ε δ : ℕ → ℝ) (t : ℕ → ℝ) (d : ι → ℕ → ℝ)
    (T : ℕ → Set (E p)) (κ₀ : ℝ) (d₀ : ι → ℝ)
    (S : ι → ℝ≥0∞)
    (ht : Tendsto t atTop (𝓝[≠] (0 : ℝ)))
    (ha : ∀ i ∈ I, ∀ᶠ n in atTop,
      M.localLinePoint (h i) (t n) ∈ T n)
    (hb : ∀ᶠ n in atTop, M.center ∈ T n)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hd : ∀ i ∈ I, ∀ n, 0 ≤ d i n)
    (hκ₀ : 0 < κ₀)
    (hκ : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ₀))
    (hκne : ∀ᶠ n in atTop, dpKappa (ε n) (δ n) ≠ 0)
    (hdlim : ∀ i ∈ I, Tendsto (d i) atTop (𝓝 (d₀ i)))
    (hTV : ∀ i ∈ I, ∀ᶠ n in atTop,
      (probabilityTV (M.localLineLaw (h i) (t n)) M.centerLaw).toReal =
        d i n / dpTau n (ε n) (δ n))
    (hS : ∀ i ∈ I, S i ≠ ∞)
    (hsep : ∀ i ∈ I, Tendsto (fun n =>
      ENNReal.ofReal (dpSigmaSq n (ε n) (δ n)) *
        ENNReal.ofReal (t n ^ 2 * (⟪h i, W (h i)⟫ / 8))) atTop (𝓝 (S i))) :
    I.sup' hI (fun i => S i *
      (1 - ENNReal.ofReal (dpProfilePhi κ₀ (d₀ i)))) ≤
      I.sup' hI (fun i => liminf (fun n =>
        ENNReal.ofReal (dpSigmaSq n (ε n) (δ n)) *
          approxDPMinimaxRisk (fun s => M.localLineLaw (h i) s)
            (fun s => M.localLinePoint (h i) s) n
            (ε n) (δ n) W
            ({s | M.localLinePoint (h i) s ∈ T n})) atTop) := by
  apply Finset.sup'_le hI
  intro i hi
  calc
    S i * (1 - ENNReal.ofReal (dpProfilePhi κ₀ (d₀ i))) ≤
        liminf (fun n =>
          ENNReal.ofReal (dpSigmaSq n (ε n) (δ n)) *
            approxDPMinimaxRisk (fun s => M.localLineLaw (h i) s)
              (fun s => M.localLinePoint (h i) s) n
              (ε n) (δ n) W
              ({s | M.localLinePoint (h i) s ∈ T n})) atTop :=
      approxDPMinimaxRisk_liminf_ge_centralL1_tangent_pair
        M (h i) W hW ε δ t (d i) T κ₀ (d₀ i) (S i) ht
        (ha i hi) hb hε hδ (hd i hi) hκ₀ hκ hκne (hdlim i hi)
        (hTV i hi) (hS i hi) (hsep i hi)
    _ ≤ I.sup' hI (fun j => liminf (fun n =>
        ENNReal.ofReal (dpSigmaSq n (ε n) (δ n)) *
          approxDPMinimaxRisk (fun s => M.localLineLaw (h j) s)
            (fun s => M.localLinePoint (h j) s) n
            (ε n) (δ n) W
            ({s | M.localLinePoint (h j) s ∈ T n})) atTop) :=
      Finset.le_sup' (fun j => liminf (fun n =>
        ENNReal.ofReal (dpSigmaSq n (ε n) (δ n)) *
          approxDPMinimaxRisk (fun s => M.localLineLaw (h j) s)
            (fun s => M.localLinePoint (h j) s) n
            (ε n) (δ n) W
            ({s | M.localLinePoint (h j) s ∈ T n})) atTop) hi


end CentralL1DensityModel

end FormalDP
