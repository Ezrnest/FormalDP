import FormalDP.Papers.PreciseEfficiency.Setup.DPFiniteProfileLimit
import FormalDP.PrivateStatistics.ProfileRisk

/-!
# Papers / PreciseEfficiency / Setup / DPFiniteProfileRisk

The finite local-profile argument first gives an affine inequality for every
measurable output event.  This file records the exact bounded-loss version
needed by risk calculations.  It is a measure-level interface: convergence of
the two output laws and the numerical profile coefficients remain explicit
hypotheses, and no count CLT or attainment claim is hidden in the statement.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace FormalDP

/-! ## Event inequalities to bounded nonnegative losses -/

/-- An affine event inequality controls every bounded nonnegative measurable
loss.  The factor multiplying the defect is the loss bound, including the
zero-bound endpoint. -/
theorem measure_affine_lintegral_le
    {Y : Type*} [MeasurableSpace Y]
    (P Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (c b : ℝ≥0∞)
    (h : ∀ A : Set Y, MeasurableSet A → Q A ≤ c * P A + b)
    (loss : Y → ℝ≥0∞) (hloss : Measurable loss)
    (B : NNReal) (hB : ∀ y, loss y ≤ B) :
    (∫⁻ y, loss y ∂Q) ≤
      c * (∫⁻ y, loss y ∂P) + (B : ℝ≥0∞) * b := by
  by_cases hB0 : B = 0
  · have hloss0 : ∀ y, loss y = 0 := by
      intro y
      exact nonpos_iff_eq_zero.mp (by simpa [hB0] using hB y)
    simp_rw [hloss0]
    simp
  · let φ : RandomizedTest Y :=
      { toFun := fun y => loss y / (B : ℝ≥0∞)
        measurable := hloss.div_const _
        le_one := by
          intro y
          apply (ENNReal.div_le_iff (ENNReal.coe_ne_zero.mpr hB0)
            ENNReal.coe_ne_top).mpr
          simpa using hB y }
    have htest := randomizedTest_rejection_le_of_event_le P Q c b h φ
    have hscale (R : Measure Y) :
        (B : ℝ≥0∞) * (∫⁻ y, loss y / (B : ℝ≥0∞) ∂R) =
          ∫⁻ y, loss y ∂R := by
      calc
        (B : ℝ≥0∞) * (∫⁻ y, loss y / (B : ℝ≥0∞) ∂R) =
            (∫⁻ y, loss y / (B : ℝ≥0∞) ∂R) * (B : ℝ≥0∞) := by
              rw [mul_comm]
        _ = ∫⁻ y, (loss y / (B : ℝ≥0∞)) * (B : ℝ≥0∞) ∂R := by
              rw [lintegral_mul_const]
              exact hloss.div_const _
        _ = ∫⁻ y, loss y ∂R := by
              apply lintegral_congr
              intro y
              exact ENNReal.div_mul_cancel (ENNReal.coe_ne_zero.mpr hB0)
                ENNReal.coe_ne_top
    calc
      (∫⁻ y, loss y ∂Q) =
          (B : ℝ≥0∞) * φ.rejection Q := by
            change (∫⁻ y, loss y ∂Q) =
              (B : ℝ≥0∞) * (∫⁻ y, loss y / (B : ℝ≥0∞) ∂Q)
            exact (hscale Q).symm
      _ ≤ (B : ℝ≥0∞) * (c * φ.rejection P + b) :=
        mul_le_mul_of_nonneg_left htest (by positivity)
      _ = c * (∫⁻ y, loss y ∂P) + (B : ℝ≥0∞) * b := by
        change (B : ℝ≥0∞) *
            (c * (∫⁻ y, loss y / (B : ℝ≥0∞) ∂P) + b) = _
        rw [mul_add]
        calc
          (B : ℝ≥0∞) * (c * (∫⁻ y, loss y / (B : ℝ≥0∞) ∂P)) +
              (B : ℝ≥0∞) * b =
              c * ((B : ℝ≥0∞) * (∫⁻ y, loss y / (B : ℝ≥0∞) ∂P)) +
                (B : ℝ≥0∞) * b := by ring
          _ = c * (∫⁻ y, loss y ∂P) + (B : ℝ≥0∞) * b := by
            rw [hscale P]

/-! ## Monotone truncation closure -/

/- A defect term for a bounded truncation is multiplied by the truncation
bound.  For an unbounded loss this product must have a finite limit before an
affine inequality can be passed to the limit.  The following interface keeps
that condition, the two integrability assumptions, and the finite factor
assumption explicit. -/

/-- An affine event inequality passes through a monotone sequence of bounded
nonnegative measurable truncations.  The pointwise truncations converge to an
(unbounded) loss, while the truncation-bound times the defect converges to the
explicit finite value `β`.  This is a measure-level closure statement; it
makes no claim that a positive defect admits such a truncation in a particular
application. -/
theorem measure_affine_lintegral_le_of_monotone_truncation
    {Y : Type*} [MeasurableSpace Y]
    (P Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (c b : ℝ≥0∞)
    (h : ∀ A : Set Y, MeasurableSet A → Q A ≤ c * P A + b)
    (loss : Y → ℝ≥0∞)
    (trunc : ℕ → Y → ℝ≥0∞) (B : ℕ → NNReal)
    (htrunc_meas : ∀ k, Measurable (trunc k))
    (htrunc_mono : Monotone trunc)
    (htrunc_bound : ∀ k y, trunc k y ≤ (B k : ℝ≥0∞))
    (htrunc_tendsto : ∀ y,
      Tendsto (fun k => trunc k y) atTop (𝓝 (loss y)))
    (β : ℝ≥0∞)
    (hdefect : Tendsto (fun k : ℕ => (B k : ℝ≥0∞) * b) atTop (𝓝 β))
    (hcfin : c ≠ ∞) :
    (∫⁻ y, loss y ∂Q) ≤
      c * (∫⁻ y, loss y ∂P) + β := by
  have hP_tendsto : Tendsto
      (fun k : ℕ => ∫⁻ y, trunc k y ∂P) atTop
      (𝓝 (∫⁻ y, loss y ∂P)) := by
    apply lintegral_tendsto_of_tendsto_of_monotone
    · intro k
      exact (htrunc_meas k).aemeasurable
    · exact Eventually.of_forall
        (fun y => fun i j hij => htrunc_mono hij y)
    · exact Eventually.of_forall htrunc_tendsto
  have hQ_tendsto : Tendsto
      (fun k : ℕ => ∫⁻ y, trunc k y ∂Q) atTop
      (𝓝 (∫⁻ y, loss y ∂Q)) := by
    apply lintegral_tendsto_of_tendsto_of_monotone
    · intro k
      exact (htrunc_meas k).aemeasurable
    · exact Eventually.of_forall
        (fun y => fun i j hij => htrunc_mono hij y)
    · exact Eventually.of_forall htrunc_tendsto
  have hbound : ∀ k : ℕ,
      (∫⁻ y, trunc k y ∂Q) ≤
        c * (∫⁻ y, trunc k y ∂P) + (B k : ℝ≥0∞) * b := by
    intro k
    exact measure_affine_lintegral_le P Q c b h (trunc k) (htrunc_meas k)
      (B k) (htrunc_bound k)
  have hright : Tendsto
      (fun k : ℕ => c * (∫⁻ y, trunc k y ∂P) +
        (B k : ℝ≥0∞) * b) atTop
      (𝓝 (c * (∫⁻ y, loss y ∂P) + β)) := by
    exact ((ENNReal.continuous_const_mul hcfin).continuousAt.tendsto.comp
      hP_tendsto).add hdefect
  exact le_of_tendsto_of_tendsto hQ_tendsto hright
    (Eventually.of_forall hbound)

/-- The preceding closure with the canonical truncations
`loss ∧ k`.  The only defect information used is the explicit convergence of
`k * b`; in particular, a positive constant defect cannot be silently
discarded when an unbounded loss is introduced. -/
theorem measure_affine_lintegral_le_of_min_truncation
    {Y : Type*} [MeasurableSpace Y]
    (P Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (c b : ℝ≥0∞)
    (h : ∀ A : Set Y, MeasurableSet A → Q A ≤ c * P A + b)
    (loss : Y → ℝ≥0∞) (hloss : Measurable loss)
    (β : ℝ≥0∞)
    (hdefect : Tendsto (fun k : ℕ => (k : ℝ≥0∞) * b) atTop (𝓝 β))
    (hcfin : c ≠ ∞) :
    (∫⁻ y, loss y ∂Q) ≤
      c * (∫⁻ y, loss y ∂P) + β := by
  let trunc : ℕ → Y → ℝ≥0∞ := fun k y => min (loss y) (k : ℝ≥0∞)
  have htrunc_meas : ∀ k, Measurable (trunc k) := by
    intro k
    exact hloss.min measurable_const
  have htrunc_mono : Monotone trunc := by
    intro i j hij y
    exact min_le_min_left _ (by
      change (i : ℝ≥0∞) ≤ (j : ℝ≥0∞)
      rw [← ENNReal.coe_natCast, ← ENNReal.coe_natCast]
      exact_mod_cast hij)
  have htrunc_bound : ∀ k y, trunc k y ≤ (k : NNReal) := by
    intro k y
    exact min_le_right _ _
  have hcast : Tendsto (fun k : ℕ => (k : ℝ≥0∞)) atTop (𝓝 ∞) := by
    rw [← ENNReal.iSup_natCast]
    apply tendsto_atTop_iSup
    intro i j hij
    change (i : ℝ≥0∞) ≤ (j : ℝ≥0∞)
    rw [← ENNReal.coe_natCast, ← ENNReal.coe_natCast]
    exact_mod_cast hij
  have htrunc_tendsto : ∀ y,
      Tendsto (fun k : ℕ => trunc k y) atTop (𝓝 (loss y)) := by
    intro y
    dsimp [trunc]
    simpa using (tendsto_const_nhds.min hcast :
      Tendsto (fun k : ℕ => min (loss y) (k : ℝ≥0∞)) atTop
        (𝓝 (min (loss y) ∞)))
  exact measure_affine_lintegral_le_of_monotone_truncation
    P Q c b h loss trunc (fun k => k) htrunc_meas htrunc_mono
    htrunc_bound htrunc_tendsto β hdefect hcfin

/-! ## Pure multiplicative closure -/

/-- A pure multiplicative event inequality controls an arbitrary nonnegative
loss by monotone truncation.  No finiteness of either integral is assumed;
the only coefficient condition is the finite multiplier needed for its
continuity on `ℝ≥0∞`. -/
theorem measure_lintegral_le_of_event_le
    {Y : Type*} [MeasurableSpace Y]
    (P Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (c : ℝ≥0∞)
    (h : ∀ A : Set Y, MeasurableSet A → Q A ≤ c * P A)
    (loss : Y → ℝ≥0∞) (hloss : Measurable loss)
    (hcfin : c ≠ ∞) :
    (∫⁻ y, loss y ∂Q) ≤ c * (∫⁻ y, loss y ∂P) := by
  have hevent : ∀ A : Set Y, MeasurableSet A →
      Q A ≤ c * P A + 0 := by
    intro A hA
    simpa using h A hA
  have hzero : Tendsto (fun k : ℕ => (k : ℝ≥0∞) * 0) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop
      (𝓝 0))
  simpa using measure_affine_lintegral_le_of_min_truncation
    P Q c 0 hevent loss hloss 0 hzero hcfin

/- A pure profile has no additive defect, so the same argument controls an
   arbitrary nonnegative measurable loss, including unbounded quadratic
   losses.  This is kept at the paper setup layer because the general affine
   defect case needs the explicit truncation budget above. -/
theorem ProfileKernel.lintegral_le_of_pure_profile
    {E Z : Type*} [MeasurableSpace E] [MeasurableSpace Z]
    [PseudoMetricSpace E]
    (K : ProfileKernel (1 : ℝ) E Z) (x y : E)
    (loss : Z → ℝ≥0∞) (hloss : Measurable loss) :
    (∫⁻ z, loss z ∂K.kernel x) ≤
      profileFactor 1 (dist x y) *
        (∫⁻ z, loss z ∂K.kernel y) := by
  apply measure_lintegral_le_of_event_le (K.kernel y) (K.kernel x)
    (profileFactor 1 (dist x y)) ?_ loss hloss ENNReal.ofReal_ne_top
  intro A hA
  simpa only [profileDefect_one, add_zero] using K.profile x y A hA

/-! ## Finite local profile limits -/

/-- The moving-law finite-profile event limit already proved in
`DPFiniteProfileLimit` can be consumed directly as a bounded-loss risk bound.
The output-law TV limits and all budget/profile assumptions stay visible. -/
theorem mixedIID_record_contraction_profile_lintegral_le_of_tendsto
    {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (P Q : ℕ → Measure X) (M : ∀ n : ℕ, Mechanism X Z n)
    [hPprob : ∀ n, IsProbabilityMeasure (P n)]
    [hQprob : ∀ n, IsProbabilityMeasure (Q n)]
    {ε δ d : ℕ → ℝ} {κ₀ d₀ : ℝ}
    (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hd : ∀ n, 0 ≤ d n)
    (hκ₀ : 0 < κ₀)
    (hκ : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ₀))
    (hκne : ∀ᶠ n in atTop, dpKappa (ε n) (δ n) ≠ 0)
    (hdlim : Tendsto d atTop (𝓝 d₀))
    (hscale : ∀ᶠ n in atTop,
      (probabilityTV (P n) (Q n)).toReal =
        d n / dpTau n (ε n) (δ n))
    (μ_lim ν_lim : Measure Z)
    [IsProbabilityMeasure μ_lim] [IsProbabilityMeasure ν_lim]
    (hμ : Tendsto
      (fun n => probabilityTV
        ((M n).kernel ∘ₘ mixedIIDLaw (P n) (Q n) n n) μ_lim)
      atTop (𝓝 0))
    (hν : Tendsto
      (fun n => probabilityTV
        ((M n).kernel ∘ₘ mixedIIDLaw (P n) (Q n) 0 n) ν_lim)
      atTop (𝓝 0))
    (loss : Z → ℝ≥0∞) (hloss : Measurable loss)
    (B : NNReal) (hB : ∀ z, loss z ≤ B) :
    (∫⁻ z, loss z ∂μ_lim) ≤
      profileFactor κ₀ d₀ * (∫⁻ z, loss z ∂ν_lim) +
        (B : ℝ≥0∞) * profileDefect κ₀ d₀ := by
  have hEvent := mixedIID_record_contraction_profile_limit_of_tendsto
    P Q M hM hε hδ hd hκ₀ hκ hκne hdlim hscale μ_lim ν_lim hμ hν
  exact measure_affine_lintegral_le ν_lim μ_lim
    (profileFactor κ₀ d₀) (profileDefect κ₀ d₀) hEvent loss hloss B hB

/-! The bounded-loss bridge above is sufficient for bounded continuous tests,
but the quadratic loss used by the efficiency theorem is unbounded.  The next
wrapper exposes the exact extra condition needed to pass the finite-profile
event limit through monotone truncation: the truncation bound times the
limiting defect must itself have a finite limit. -/

theorem mixedIID_record_contraction_profile_lintegral_le_of_tendsto_min_truncation
    {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (P Q : ℕ → Measure X) (M : ∀ n : ℕ, Mechanism X Z n)
    [hPprob : ∀ n, IsProbabilityMeasure (P n)]
    [hQprob : ∀ n, IsProbabilityMeasure (Q n)]
    {ε δ d : ℕ → ℝ} {κ₀ d₀ : ℝ}
    (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hd : ∀ n, 0 ≤ d n)
    (hκ₀ : 0 < κ₀)
    (hκ : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ₀))
    (hκne : ∀ᶠ n in atTop, dpKappa (ε n) (δ n) ≠ 0)
    (hdlim : Tendsto d atTop (𝓝 d₀))
    (hscale : ∀ᶠ n in atTop,
      (probabilityTV (P n) (Q n)).toReal =
        d n / dpTau n (ε n) (δ n))
    (μ_lim ν_lim : Measure Z)
    [IsProbabilityMeasure μ_lim] [IsProbabilityMeasure ν_lim]
    (hμ : Tendsto
      (fun n => probabilityTV
        ((M n).kernel ∘ₘ mixedIIDLaw (P n) (Q n) n n) μ_lim)
      atTop (𝓝 0))
    (hν : Tendsto
      (fun n => probabilityTV
        ((M n).kernel ∘ₘ mixedIIDLaw (P n) (Q n) 0 n) ν_lim)
      atTop (𝓝 0))
    (loss : Z → ℝ≥0∞) (hloss : Measurable loss)
    (β : ℝ≥0∞)
    (hdefect : Tendsto
      (fun k : ℕ => (k : ℝ≥0∞) * profileDefect κ₀ d₀)
      atTop (𝓝 β))
    (hcoef : profileFactor κ₀ d₀ ≠ ∞) :
    (∫⁻ z, loss z ∂μ_lim) ≤
      profileFactor κ₀ d₀ * (∫⁻ z, loss z ∂ν_lim) + β := by
  have hEvent := mixedIID_record_contraction_profile_limit_of_tendsto
    P Q M hM hε hδ hd hκ₀ hκ hκne hdlim hscale μ_lim ν_lim hμ hν
  exact measure_affine_lintegral_le_of_min_truncation
    ν_lim μ_lim (profileFactor κ₀ d₀) (profileDefect κ₀ d₀)
    hEvent loss hloss β hdefect hcoef

/-! The same moving-law inequality can be consumed directly by a fixed
profile kernel.  Writing the limit laws as `R.bind K.kernel` and
`S.bind K.kernel` exposes the risk object used by finite-profile arguments,
while the convergence of those output laws remains an explicit hypothesis. -/

/-- A moving finite-profile DP inequality yields an affine bound between the
corresponding `profileRisk`s whenever the two limiting output laws are the
pushforwards of profile input laws through one fixed profile kernel. -/
theorem mixedIID_record_contraction_profileRisk_le_of_tendsto
    {X E Z : Type*} [MeasurableSpace X] [MeasurableSpace E]
    [MeasurableSpace Z] [PseudoMetricSpace E]
    {ε δ d : ℕ → ℝ} {κ₀ d₀ : ℝ}
    (K : ProfileKernel κ₀ E Z)
    (P Q : ℕ → Measure X) (M : ∀ n : ℕ, Mechanism X Z n)
    [hPprob : ∀ n, IsProbabilityMeasure (P n)]
    [hQprob : ∀ n, IsProbabilityMeasure (Q n)]
    (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hd : ∀ n, 0 ≤ d n)
    (hκ₀ : 0 < κ₀)
    (hκ : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ₀))
    (hκne : ∀ᶠ n in atTop, dpKappa (ε n) (δ n) ≠ 0)
    (hdlim : Tendsto d atTop (𝓝 d₀))
    (hscale : ∀ᶠ n in atTop,
      (probabilityTV (P n) (Q n)).toReal =
        d n / dpTau n (ε n) (δ n))
    (R S : Measure E) [IsProbabilityMeasure R] [IsProbabilityMeasure S]
    (hR : Tendsto
      (fun n => probabilityTV
        ((M n).kernel ∘ₘ mixedIIDLaw (P n) (Q n) n n)
        (R.bind K.kernel)) atTop (𝓝 0))
    (hS : Tendsto
      (fun n => probabilityTV
        ((M n).kernel ∘ₘ mixedIIDLaw (P n) (Q n) 0 n)
        (S.bind K.kernel)) atTop (𝓝 0))
    (loss : Z → ℝ≥0∞) (hloss : Measurable loss)
    (B : NNReal) (hB : ∀ z, loss z ≤ B) :
    profileRisk K R loss ≤
      profileFactor κ₀ d₀ * profileRisk K S loss +
        (B : ℝ≥0∞) * profileDefect κ₀ d₀ := by
  have hbound := mixedIID_record_contraction_profile_lintegral_le_of_tendsto
    P Q M hM hε hδ hd hκ₀ hκ hκne hdlim hscale
    (R.bind K.kernel) (S.bind K.kernel) hR hS loss hloss B hB
  rw [profileRisk_eq_bind K R loss hloss,
    profileRisk_eq_bind K S loss hloss]
  exact hbound

/-! ## Zero-share risk closure -/

/-- The zero-share moving-law event bound has the same bounded-loss
    consequence as the positive-share version.  The eventual zero-share and
    nonzero-record-scale conditions remain explicit, because they are needed
    by the finite DP coefficient bridge. -/
theorem mixedIID_record_contraction_profile_lintegral_le_of_zero_share_tendsto
    {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (P Q : ℕ → Measure X) (M : ∀ n : ℕ, Mechanism X Z n)
    [hPprob : ∀ n, IsProbabilityMeasure (P n)]
    [hQprob : ∀ n, IsProbabilityMeasure (Q n)]
    {ε δ d : ℕ → ℝ} {d₀ : ℝ}
    (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hd : ∀ n, 0 ≤ d n) (hd₀ : 0 ≤ d₀)
    (hκ : ∀ᶠ n in atTop, dpKappa (ε n) (δ n) = 0)
    (hγne : ∀ᶠ n in atTop, dpGamma (ε n) (δ n) ≠ 0)
    (hdlim : Tendsto d atTop (𝓝 d₀))
    (hscale : ∀ᶠ n in atTop,
      (probabilityTV (P n) (Q n)).toReal =
        d n / dpTau n (ε n) (δ n))
    (μ_lim ν_lim : Measure Z)
    [IsProbabilityMeasure μ_lim] [IsProbabilityMeasure ν_lim]
    (hμ : Tendsto
      (fun n => probabilityTV
        ((M n).kernel ∘ₘ mixedIIDLaw (P n) (Q n) n n) μ_lim)
      atTop (𝓝 0))
    (hν : Tendsto
      (fun n => probabilityTV
        ((M n).kernel ∘ₘ mixedIIDLaw (P n) (Q n) 0 n) ν_lim)
      atTop (𝓝 0))
    (loss : Z → ℝ≥0∞) (hloss : Measurable loss)
    (B : NNReal) (hB : ∀ z, loss z ≤ B) :
    (∫⁻ z, loss z ∂μ_lim) ≤
      profileFactor 0 d₀ * (∫⁻ z, loss z ∂ν_lim) +
        (B : ℝ≥0∞) * profileDefect 0 d₀ := by
  have hEvent := mixedIID_record_contraction_profile_limit_of_zero_share
    P Q M hM hε hδ hd hd₀ hκ hγne hdlim hscale μ_lim ν_lim hμ hν
  exact measure_affine_lintegral_le ν_lim μ_lim
    (profileFactor 0 d₀) (profileDefect 0 d₀) hEvent loss hloss B hB

/-- The preceding zero-share closure in `profileRisk` form.  The two limit
    laws are written as binds through one fixed `κ = 0` profile kernel, so the
    result can be consumed by the same finite-profile risk arguments used at
    positive share. -/
theorem mixedIID_record_contraction_profileRisk_le_of_zero_share_tendsto
    {X E Z : Type*} [MeasurableSpace X] [MeasurableSpace E]
    [MeasurableSpace Z] [PseudoMetricSpace E]
    (K : ProfileKernel 0 E Z)
    (P Q : ℕ → Measure X) (M : ∀ n : ℕ, Mechanism X Z n)
    [hPprob : ∀ n, IsProbabilityMeasure (P n)]
    [hQprob : ∀ n, IsProbabilityMeasure (Q n)]
    {ε δ d : ℕ → ℝ} {d₀ : ℝ}
    (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hd : ∀ n, 0 ≤ d n) (hd₀ : 0 ≤ d₀)
    (hκ : ∀ᶠ n in atTop, dpKappa (ε n) (δ n) = 0)
    (hγne : ∀ᶠ n in atTop, dpGamma (ε n) (δ n) ≠ 0)
    (hdlim : Tendsto d atTop (𝓝 d₀))
    (hscale : ∀ᶠ n in atTop,
      (probabilityTV (P n) (Q n)).toReal =
        d n / dpTau n (ε n) (δ n))
    (R S : Measure E) [IsProbabilityMeasure R] [IsProbabilityMeasure S]
    (hR : Tendsto
      (fun n => probabilityTV
        ((M n).kernel ∘ₘ mixedIIDLaw (P n) (Q n) n n)
        (R.bind K.kernel)) atTop (𝓝 0))
    (hS : Tendsto
      (fun n => probabilityTV
        ((M n).kernel ∘ₘ mixedIIDLaw (P n) (Q n) 0 n)
        (S.bind K.kernel)) atTop (𝓝 0))
    (loss : Z → ℝ≥0∞) (hloss : Measurable loss)
    (B : NNReal) (hB : ∀ z, loss z ≤ B) :
    profileRisk K R loss ≤
      profileFactor 0 d₀ * profileRisk K S loss +
        (B : ℝ≥0∞) * profileDefect 0 d₀ := by
  have hbound := mixedIID_record_contraction_profile_lintegral_le_of_zero_share_tendsto
    P Q M hM hε hδ hd hd₀ hκ hγne hdlim hscale
    (R.bind K.kernel) (S.bind K.kernel) hR hS loss hloss B hB
  rw [profileRisk_eq_bind K R loss hloss,
    profileRisk_eq_bind K S loss hloss]
  exact hbound

end FormalDP

end
