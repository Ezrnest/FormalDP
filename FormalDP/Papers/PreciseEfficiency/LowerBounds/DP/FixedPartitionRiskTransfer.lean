import FormalDP.Papers.PreciseEfficiency.LowerBounds.DP.FrozenComparisonIID
import FormalDP.Papers.PreciseEfficiency.LowerBounds.DP.FiniteWindowCountTransfer
import FormalDP.Privacy.ApproximateDPReconstruction
import FormalDP.PrivateStatistics.Risk.Minimax
import FormalDP.Statistics.Decision.Risk

/-!
# Fixed-partition risk transfer for approximate DP

The risk transfer uses
`lem:fixed-partition-risk-transfer` and `eq:fixed-partition-risk-transfer`.

`fixedPartitionCenteredMechanism` normalizes the actual estimator, and
`fixedPartitionProjectedWindowRisk` projects its output onto a weighted ball.
Private categorical reconstruction preserves the original budget and identifies
the resulting output with the frozen product experiment. The bounded loss
costs at most `4 r²` times its input total-variation error. The generic transfer
interfaces keep the frozen-law identity and TV comparison explicit.

The actual finite-window suppliers no longer assume a categorical risk lower
bound. `fixedPartition_fixedTarget_lower_of_model` applies the common count
profile limit to the same reconstructed, centered and projected mechanism.
The clipping bound ensures that converting its extended risk liminf to a real
number does not erase infinite risk. `fixedPartition_categorical_lower_of_model`
further derives the uniform moving-target error from center differentiability
and consumes it through the fixed-target comparison, with no remaining
`hWindowLowerJ` or supplied error sequence.

The extended-risk assembly `fixedPartition_modelRisk_lower_of_tv` only uses
TV on the fixed window and eventual projection validity. It keeps infinite
original risks and derives the exact residual bound by removing a TV slack.
`FixedPartitionModel` supplies the chart, conditional laws, TV residual and a
partition-independent projection radius from an actual DQM model. Score-window
inclusion and refinement remain subsequent operations. The lower-bound layer
uses the shared `dpExpandingWindowValue` in the original zero-sum half-L¹
coordinates, without importing the efficiency layer's projective constant.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace FormalDP

/-! ## Step 1: the finite-`liminf` reduction -/

/-- **Step 1 of `lem:fixed-partition-risk-transfer`.**  A lower bound for a
`liminf` needs to be checked only along strictly monotone subsequences on which
the `liminf` is finite.  The manuscript's "the claim is immediate if `L = +∞`,
so pass to a subsequence attaining a finite lower limit" is the case `u = id`:
when `liminf a` is finite the identity subsequence is the required one, so the
reduction costs nothing. -/
theorem fixedPartition_liminf_ge_of_finite_subsequence
    {a : ℕ → ℝ≥0∞} {c : ℝ≥0∞}
    (h : ∀ u : ℕ → ℕ, StrictMono u → liminf (fun n => a (u n)) atTop < ⊤ →
      c ≤ liminf (fun n => a (u n)) atTop) :
    c ≤ liminf a atTop := by
  rcases lt_or_ge (liminf a atTop) ⊤ with hfin | htop
  · exact h id strictMono_id (by simpa only [id_eq] using hfin)
  · exact le_top.trans htop

/-! ## Step 2: the window risk and the projection onto a `W`-ball -/

/-- The normalized risk of a mechanism over the local window `‖h‖ ≤ R`, against
an `h`-dependent loss: `sup_{h ∈ RK₀} E_{P_h} loss h`.  With `P h` the local
experiment at `θ₀ + σ h` and `loss h z = ‖z − w(h)‖²_W` this is (minus the
centering, which is applied to the mechanism) the inner supremum of `L`. -/
def fixedPartitionWindowRisk {X : Type*} [MeasurableSpace X] {p d : ℕ} {n : ℕ}
    (M : Mechanism X (E d) n) (P : E p → Measure X) (loss : E p → E d → ℝ≥0∞)
    (R : ℝ) : ℝ≥0∞ :=
  ⨆ h : {h : E p // ‖h‖ ≤ R}, mechanismRisk M (iidLaw (P h.val) n) (loss h.val)

/-- The quadratic window risk at the ideal targets `w`: the object whose
`liminf` is the `L` of `eq:fixed-partition-risk-transfer` after centering. -/
def fixedPartitionQuadraticWindowRisk {X : Type*} [MeasurableSpace X] {p d : ℕ} {n : ℕ}
    (M : Mechanism X (E d) n) (P : E p → Measure X) (W : E d →L[ℝ] E d)
    (w : E p → E d) (R : ℝ) : ℝ≥0∞ :=
  fixedPartitionWindowRisk M P (fun h z => quadraticLoss W (w h) z) R

/-- The window risk after projecting the output onto the closed `W`-ball of
radius `r`: the loss at the projected output is
`quadraticLoss W (w h) (weightedRadialClip W 0 r z)`. -/
def fixedPartitionProjectedWindowRisk {X : Type*} [MeasurableSpace X] {p d : ℕ} {n : ℕ}
    (M : Mechanism X (E d) n) (P : E p → Measure X) (W : E d →L[ℝ] E d)
    (w : E p → E d) (R r : ℝ) : ℝ≥0∞ :=
  fixedPartitionWindowRisk M P
    (fun h z => quadraticLoss W (w h) (weightedRadialClip W 0 r z)) R

/-- `U_n = σ_n^{-1}(ψ̂_n − ψ(θ₀))`: the centered and scaled readout of the
mechanism, obtained by postprocessing with `centeredScaledReadout (ψ θ₀) σ⁻¹`. -/
def fixedPartitionCenteredMechanism {X : Type*} [MeasurableSpace X] {d : ℕ} {n : ℕ}
    (M : Mechanism X (E d) n) (a : E d) (σ : ℝ) : Mechanism X (E d) n :=
  M.postprocess (centeredScaledReadout a σ⁻¹) (centeredScaledReadout_measurable a σ⁻¹)

/-- `w_n(h) = σ_n^{-1}(ψ(θ₀+σ_n h) − ψ(θ₀))`, the centered target. -/
def fixedPartitionWindowTarget {p d : ℕ} (ψ : E p → E d) (θ₀ : E p) (σ : ℝ)
    (h : E p) : E d :=
  centeredScaledReadout (ψ θ₀) σ⁻¹ (ψ (θ₀ + σ • h))

/-- **Step 2a of `lem:fixed-partition-risk-transfer`.**  Projecting the readout
onto the closed `W`-ball of radius `r` does not increase the quadratic loss at
any target inside that ball.  This is the manuscript's "projection does not
increase the loss", reduced to the pointwise
`quadraticLoss_weightedRadialClip_le`. -/
theorem fixedPartition_projectedWindowRisk_le
    {X : Type*} [MeasurableSpace X] {p d n : ℕ}
    (M : Mechanism X (E d) n) (P : E p → Measure X) (W : E d →L[ℝ] E d)
    (w : E p → E d) (R r : ℝ)
    (hW : PositiveSemidefinite W) (hr : 0 ≤ r)
    (hwin : ∀ h : E p, ‖h‖ ≤ R → weightedNorm W (w h) ≤ r) :
    fixedPartitionProjectedWindowRisk M P W w R r ≤
      fixedPartitionQuadraticWindowRisk M P W w R := by
  unfold fixedPartitionProjectedWindowRisk fixedPartitionQuadraticWindowRisk
  apply iSup_le
  intro h
  apply le_iSup_of_le h
  apply lintegral_mono
  intro S
  apply lintegral_mono
  intro z
  refine quadraticLoss_weightedRadialClip_le W hW 0 r hr (w h.val) ?_ z
  simpa only [sub_zero] using hwin h.val h.property

/-- **Step 2b of `lem:fixed-partition-risk-transfer`.**  The projected loss is
bounded by `4r²`, a constant depending only on the projection radius.  This is
the manuscript's "the projected loss is bounded by a constant depending only on
`R, J, W`" (through `r`). -/
theorem fixedPartition_projectedWindowRisk_le_bound
    {X : Type*} [MeasurableSpace X] {p d n : ℕ}
    (M : Mechanism X (E d) n) (P : E p → Measure X) (W : E d →L[ℝ] E d)
    (w : E p → E d) (R r : ℝ)
    (hW : PositiveSemidefinite W) (hr : 0 ≤ r)
    (hP : ∀ h : E p, IsProbabilityMeasure (P h))
    (hwin : ∀ h : E p, ‖h‖ ≤ R → weightedNorm W (w h) ≤ r) :
    fixedPartitionProjectedWindowRisk M P W w R r ≤ ENNReal.ofReal (4 * r ^ 2) := by
  unfold fixedPartitionProjectedWindowRisk
  apply iSup_le
  intro h
  haveI := hP h.val
  have hb : ∀ z, quadraticLoss W (w h.val) (weightedRadialClip W 0 r z) ≤
      (Real.toNNReal (4 * r ^ 2) : ℝ≥0∞) := fun z =>
    quadraticLoss_weightedRadialClip_bound W hW 0 r hr (w h.val)
      (by simpa only [sub_zero] using hwin h.val h.property) z
  calc mechanismRisk M (iidLaw (P h.val) n)
        (fun z => quadraticLoss W (w h.val) (weightedRadialClip W 0 r z))
      ≤ (Real.toNNReal (4 * r ^ 2) : ℝ≥0∞) :=
        mechanismRisk_le_bound M (iidLaw (P h.val) n) _ (Real.toNNReal (4 * r ^ 2)) hb
    _ = ENNReal.ofReal (4 * r ^ 2) := by rw [ENNReal.ofReal]

/-! ## Step 3: private-sample reconstruction -/

/-- **Step 3 of `lem:fixed-partition-risk-transfer`, risk half.**  The
categorical mechanism obtained by reconstructing each record from its label
(`categoricalMechanism`) has, under the categorical parameter `q`, exactly the
risk of the original mechanism under the frozen product experiment
`iidLaw (cellKernel Q ∘ₘ q) n`.  This is
`categoricalMechanism_bind_iidLaw` (`lem:private-sample-reconstruction`, law
part) read through `mechanismRisk_iidOutputLaw`.  The admissibility half is
`isApproxDP_categoricalMechanism`, which is applied to the same projected
mechanism but is not needed for the risk identity. -/
theorem fixedPartition_mechanismRisk_categorical_eq_frozen
    {C X Z : Type*} [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C]
    [MeasurableSpace X] [MeasurableSpace Z] {n : ℕ}
    (M : Mechanism X Z n) (Q : C → Measure X) [∀ c, IsProbabilityMeasure (Q c)]
    (q : Measure C) [IsProbabilityMeasure q]
    (loss : Z → ℝ≥0∞) (hloss : Measurable loss) :
    mechanismRisk (categoricalMechanism M Q) (iidLaw q n) loss =
      mechanismRisk M (iidLaw (cellKernel Q ∘ₘ q) n) loss := by
  rw [mechanismRisk_iidOutputLaw (categoricalMechanism M Q) q loss hloss,
    mechanismRisk_iidOutputLaw M (cellKernel Q ∘ₘ q) loss hloss]
  simp only [iidOutputLaw]
  rw [categoricalMechanism_bind_iidLaw]

/-- **Step 3 of `lem:fixed-partition-risk-transfer`, window form.**  The
categorical window risk equals the frozen-product window risk, for every
`h`-dependent measurable loss.  This is the form in which the finite-window
lower bound `lem:finite-window-count-transfer` transfers from the frozen
experiment to the categorical mechanism. -/
theorem fixedPartition_windowRisk_categorical_eq_frozen
    {C X : Type*} [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C]
    [MeasurableSpace X] {p d n : ℕ}
    (M : Mechanism X (E d) n) (Q : C → Measure X) [∀ c, IsProbabilityMeasure (Q c)]
    (q : E p → Measure C) [∀ h, IsProbabilityMeasure (q h)]
    (loss : E p → E d → ℝ≥0∞) (hloss : ∀ h, Measurable (loss h))
    (R : ℝ) :
    fixedPartitionWindowRisk (categoricalMechanism M Q) q loss R =
      fixedPartitionWindowRisk M (fun h => cellKernel Q ∘ₘ q h) loss R := by
  apply iSup_congr
  intro h
  exact fixedPartition_mechanismRisk_categorical_eq_frozen M Q (q h.val) _
    (hloss h.val)

/-! ## Step 4: the bounded-loss comparison inequality -/

/-- **Step 4 of `lem:fixed-partition-risk-transfer`, core.**  The bounded-loss
comparison inequality: for two probability sampling laws, a randomized mechanism
and a measurable loss bounded by `B`, the real risks differ by at most `B` times
the probability TV of the sampling laws.  Proved from
`integral_sub_le_probabilityTV_of_bounds`; no common dominating measure, density
or privacy hypothesis is used, and the constant is `B` (not `2B`). -/
theorem fixedPartition_mechanismRisk_toReal_sub_le
    {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z] {n : ℕ}
    (K : Mechanism X Z n) (Q₁ Q₂ : Measure (Dataset X n))
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂]
    (loss : Z → ℝ≥0∞) (hloss : Measurable loss) (B : ℝ≥0) (hB : ∀ z, loss z ≤ B) :
    (mechanismRisk K Q₂ loss).toReal - (mechanismRisk K Q₁ loss).toReal ≤
      (B : ℝ) * (probabilityTV Q₁ Q₂).toReal := by
  let g : Dataset X n → ℝ≥0∞ := fun S => ∫⁻ z, loss z ∂K.kernel S
  have hg : Measurable g := measurable_conditionalRisk K loss hloss
  have hgb : ∀ S, g S ≤ (B : ℝ≥0∞) := by
    intro S
    calc g S ≤ ∫⁻ _ : Z, (B : ℝ≥0∞) ∂K.kernel S := lintegral_mono hB
      _ = _ := by simp
  have hgf : ∀ S, g S < ∞ := fun S => (hgb S).trans_lt ENNReal.coe_lt_top
  have he (P : Measure (Dataset X n)) [IsProbabilityMeasure P] :
      (mechanismRisk K P loss).toReal = ∫ S, (g S).toReal ∂P :=
    (integral_toReal hg.aemeasurable (Eventually.of_forall hgf)).symm
  rw [he Q₂, he Q₁]
  have h := integral_sub_le_probabilityTV_of_bounds Q₂ Q₁ (fun S => (g S).toReal)
    hg.ennreal_toReal 0 (B : ℝ) (fun S => ENNReal.toReal_nonneg)
    (fun S => by
      simpa only [ENNReal.coe_toReal] using
        ENNReal.toReal_mono ENNReal.coe_ne_top (hgb S))
  rw [probabilityTV_symm Q₂ Q₁] at h
  simpa using h

/-- **Step 4 of `lem:fixed-partition-risk-transfer`, window form.**  The
bounded-loss comparison inequality at the level of the window supremum: if the
frozen and actual product experiments are within `c` in probability TV uniformly
over the window, and the loss is bounded by `B`, then the two window risks differ
by at most `B · c`.  This is the inequality by which
`lem:frozen-product-transfer` changes the limiting risk. -/
theorem fixedPartition_windowRisk_le_add
    {X : Type*} [MeasurableSpace X] {p d n : ℕ}
    (K : Mechanism X (E d) n) (P₁ P₂ : E p → Measure X)
    (loss : E p → E d → ℝ≥0∞) (hloss : ∀ h, Measurable (loss h))
    {R : ℝ} (B : ℝ≥0) (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (hlossB : ∀ h : E p, ‖h‖ ≤ R → ∀ z, loss h z ≤ (B : ℝ≥0∞))
    (hP₁ : ∀ h, IsProbabilityMeasure (P₁ h)) (hP₂ : ∀ h, IsProbabilityMeasure (P₂ h))
    (hTV : ∀ h : E p, ‖h‖ ≤ R → probabilityTV (iidLaw (P₁ h) n) (iidLaw (P₂ h) n) ≤ c) :
    fixedPartitionWindowRisk K P₂ loss R ≤
      fixedPartitionWindowRisk K P₁ loss R + (B : ℝ≥0∞) * c := by
  have hbc : (B : ℝ≥0∞) * c ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top hc
  have hpoint : ∀ h : E p, ‖h‖ ≤ R → mechanismRisk K (iidLaw (P₂ h) n) (loss h) ≤
      mechanismRisk K (iidLaw (P₁ h) n) (loss h) + (B : ℝ≥0∞) * c := by
    intro h hh
    haveI := hP₁ h
    haveI := hP₂ h
    have hfin₁ : mechanismRisk K (iidLaw (P₁ h) n) (loss h) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.coe_ne_top
        (mechanismRisk_le_bound K (iidLaw (P₁ h) n) _ B (hlossB h hh))
    have hfin₂ : mechanismRisk K (iidLaw (P₂ h) n) (loss h) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.coe_ne_top
        (mechanismRisk_le_bound K (iidLaw (P₂ h) n) _ B (hlossB h hh))
    have h4 := fixedPartition_mechanismRisk_toReal_sub_le K (iidLaw (P₁ h) n)
      (iidLaw (P₂ h) n) (loss h) (hloss h) B (hlossB h hh)
    have h4' : (mechanismRisk K (iidLaw (P₂ h) n) (loss h)).toReal -
        (mechanismRisk K (iidLaw (P₁ h) n) (loss h)).toReal ≤ (B : ℝ) * c.toReal :=
      h4.trans (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hc (hTV h hh)) (by positivity))
    refine (ENNReal.toReal_le_toReal hfin₂ (ENNReal.add_ne_top.mpr ⟨hfin₁, hbc⟩)).mp ?_
    rw [ENNReal.toReal_add hfin₁ hbc, ENNReal.toReal_mul, ENNReal.coe_toReal]
    linarith
  have hsup : fixedPartitionWindowRisk K P₂ loss R ≤
      fixedPartitionWindowRisk K P₁ loss R + (B : ℝ≥0∞) * c := by
    unfold fixedPartitionWindowRisk
    apply iSup_le
    intro h
    haveI := hP₁ h.val
    exact (hpoint h.val h.property).trans (add_le_add
      (le_iSup (f := fun h : {h : E p // ‖h‖ ≤ R} =>
        mechanismRisk K (iidLaw (P₁ h.val) n) (loss h.val)) h) le_rfl)
  exact hsup

/-- Real-valued wrapper of the bounded window comparison. The extended
comparison `fixedPartition_windowRisk_le_add` only needs TV on the window. -/
theorem fixedPartition_windowRisk_toReal_sub_le
    {X : Type*} [MeasurableSpace X] {p d n : ℕ}
    (K : Mechanism X (E d) n) (P₁ P₂ : E p → Measure X)
    (loss : E p → E d → ℝ≥0∞) (hloss : ∀ h, Measurable (loss h))
    {R : ℝ} (B : ℝ≥0) (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (hlossB : ∀ h : E p, ‖h‖ ≤ R → ∀ z, loss h z ≤ (B : ℝ≥0∞))
    (hP₁ : ∀ h, IsProbabilityMeasure (P₁ h)) (hP₂ : ∀ h, IsProbabilityMeasure (P₂ h))
    (hTV : ∀ h : E p, probabilityTV (iidLaw (P₁ h) n) (iidLaw (P₂ h) n) ≤ c) :
    (fixedPartitionWindowRisk K P₂ loss R).toReal ≤
      (fixedPartitionWindowRisk K P₁ loss R).toReal + (B : ℝ) * c.toReal := by
  have hbc : (B : ℝ≥0∞) * c ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top hc
  have hsup := fixedPartition_windowRisk_le_add K P₁ P₂ loss hloss B c hc
    hlossB hP₁ hP₂ (fun h _ => hTV h)
  have hfinP₂ : fixedPartitionWindowRisk K P₂ loss R ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.coe_ne_top (r := B)) ?_
    unfold fixedPartitionWindowRisk
    apply iSup_le
    intro h
    haveI := hP₂ h.val
    exact mechanismRisk_le_bound K (iidLaw (P₂ h.val) n) _ B (hlossB h.val h.property)
  have hfinP₁ : fixedPartitionWindowRisk K P₁ loss R ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.coe_ne_top (r := B)) ?_
    unfold fixedPartitionWindowRisk
    apply iSup_le
    intro h
    haveI := hP₁ h.val
    exact mechanismRisk_le_bound K (iidLaw (P₁ h.val) n) _ B (hlossB h.val h.property)
  calc (fixedPartitionWindowRisk K P₂ loss R).toReal
      ≤ (fixedPartitionWindowRisk K P₁ loss R + (B : ℝ≥0∞) * c).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfinP₁, hbc⟩) hsup
    _ = (fixedPartitionWindowRisk K P₁ loss R).toReal + (B : ℝ) * c.toReal := by
        rw [ENNReal.toReal_add hfinP₁ hbc, ENNReal.toReal_mul, ENNReal.coe_toReal]

/-! ## The closing inequality -/

/-- **The closing step of `lem:fixed-partition-risk-transfer`.**  The three
per-`n` inputs produced by steps 3 and 4 (the categorical risk equals the frozen
one, and the frozen risk exceeds the actual risk by at most `A`), together with
the finite-window lower bound `hWindowLower` of step 3, give the manuscript's
`eq:fixed-partition-risk-transfer`:

  `mfC_𝒫^{(κ,λ)}(J;W;R) − A_{λ,R,J,W} ‖s₀ − s_𝒫‖_{L²(P₀)} ≤ liminf_n (actual risk)`.

The two boundedness hypotheses are the manuscript's implicit finiteness: `κ` is
the categorical window risk, bounded by `4r²` by step 2b, and `a` is the actual
risk, bounded above exactly when `L < ∞` (step 1 disposes of the `L = +∞` case).
No subtraction is performed in `ℝ≥0∞`; the inequality is a statement about the
real-valued `liminf`, proved through `Filter.le_liminf_iff'`. -/
theorem fixedPartition_liminf_ge_sub_of_eventually_le
    {a g κ : ℕ → ℝ} {c A : ℝ}
    (hWindowLower : c ≤ liminf κ atTop)
    (hCat : ∀ᶠ n in atTop, κ n = g n)
    (hCompare : ∀ᶠ n in atTop, g n ≤ a n + A)
    (hbκ : ∃ M, ∀ᶠ n in atTop, |κ n| ≤ M)
    (hba : ∃ M, ∀ᶠ n in atTop, |a n| ≤ M) :
    c - A ≤ liminf a atTop := by
  obtain ⟨M₁, hM₁⟩ := hbκ
  obtain ⟨M₂, hM₂⟩ := hba
  have hκbdd : IsBoundedUnder (· ≥ ·) atTop κ := by
    refine ⟨-M₁, ?_⟩
    rw [Filter.eventually_map]
    filter_upwards [hM₁] with n hn
    rw [abs_le] at hn; exact hn.1
  have hκcob : IsCoboundedUnder (· ≥ ·) atTop κ := by
    refine ⟨M₁, fun b hb => ?_⟩
    rw [Filter.eventually_map] at hb
    obtain ⟨m, hmb, hmM⟩ := (hb.and hM₁).exists
    rw [abs_le] at hmM
    linarith [hmM.2]
  have habdd : IsBoundedUnder (· ≥ ·) atTop a := by
    refine ⟨-M₂, ?_⟩
    rw [Filter.eventually_map]
    filter_upwards [hM₂] with n hn
    rw [abs_le] at hn; exact hn.1
  have hacob : IsCoboundedUnder (· ≥ ·) atTop a := by
    refine ⟨M₂, fun b hb => ?_⟩
    rw [Filter.eventually_map] at hb
    obtain ⟨m, hmb, hmM⟩ := (hb.and hM₂).exists
    rw [abs_le] at hmM
    linarith [hmM.2]
  refine (Filter.le_liminf_iff' (f := atTop) (u := a) (x := c - A) hacob habdd).mpr ?_
  intro y hy
  have hyc : y + A < c := by linarith
  have h2 : ∀ᶠ n in atTop, y + A ≤ κ n :=
    (Filter.le_liminf_iff' (f := atTop) (u := κ) (x := c) hκcob hκbdd).mp hWindowLower
      (y + A) hyc
  filter_upwards [h2, hCat, hCompare] with n hn1 hn2 hn3
  linarith

/-! ## The two per-sample-size inputs, at the concrete window risks -/

/-- **Step 3 at one sample size.**  The categorical and frozen projected window
risks agree, which is how the finite-window lower bound transfers from the
categorical mechanism to the frozen product experiment. -/
theorem fixedPartition_categoricalRisk_eq_frozenRisk
    {C X : Type*} [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C]
    [MeasurableSpace X] {p d n : ℕ}
    (M : Mechanism X (E d) n) (Pbar : E p → Measure X) (Q : C → Measure X)
    [∀ c, IsProbabilityMeasure (Q c)] (q : E p → Measure C) [∀ h, IsProbabilityMeasure (q h)]
    (hFrozen : Pbar = fun h => cellKernel Q ∘ₘ q h)
    (W : E d →L[ℝ] E d) (w : E p → E d) (R r : ℝ) :
    (fixedPartitionProjectedWindowRisk (categoricalMechanism M Q) q W w R r).toReal =
      (fixedPartitionProjectedWindowRisk M Pbar W w R r).toReal := by
  rw [hFrozen]
  unfold fixedPartitionProjectedWindowRisk
  exact congrArg ENNReal.toReal
    (fixedPartition_windowRisk_categorical_eq_frozen M Q q
      (fun h z => quadraticLoss W (w h) (weightedRadialClip W 0 r z))
      (fun h => (measurable_quadraticLoss W (w h)).comp (weightedRadialClip_measurable W 0 r)) R)

/-- **Steps 2a, 2b and 4 at one sample size.**  The projected frozen risk exceeds
the unprojected actual risk by at most `4r² · cTV`: step 4 compares the two
sampling laws for the projected mechanism, and step 2a removes the projection on
the actual side.  This is the manuscript's "the bounded-loss comparison
inequality and `lem:frozen-product-transfer` change its limiting risk by at most
a constant times `‖s₀ − s_𝒫‖_{L²(P₀)}`". -/
theorem fixedPartition_frozenRisk_le_quadraticRisk_add
    {X : Type*} [MeasurableSpace X] {p d n : ℕ}
    (K : Mechanism X (E d) n) (P Pbar : E p → Measure X) (W : E d →L[ℝ] E d)
    (w : E p → E d) {R r : ℝ}
    (hW : PositiveSemidefinite W) (hr : 0 ≤ r) (hP : ∀ h : E p, IsProbabilityMeasure (P h))
    (hPbar : ∀ h : E p, IsProbabilityMeasure (Pbar h))
    (hwin : ∀ h : E p, ‖h‖ ≤ R → weightedNorm W (w h) ≤ r)
    {cTV : ℝ} (hcTV : 0 ≤ cTV)
    (hTV : ∀ h : E p, probabilityTV (iidLaw (P h) n) (iidLaw (Pbar h) n) ≤ ENNReal.ofReal cTV)
    (hfin : fixedPartitionQuadraticWindowRisk K P W w R ≠ ⊤) :
    (fixedPartitionProjectedWindowRisk K Pbar W w R r).toReal ≤
      (fixedPartitionQuadraticWindowRisk K P W w R).toReal +
        (Real.toNNReal (4 * r ^ 2) : ℝ) * cTV := by
  have h4 := fixedPartition_windowRisk_toReal_sub_le (K := K) (P₁ := P) (P₂ := Pbar)
    (loss := fun h z => quadraticLoss W (w h) (weightedRadialClip W 0 r z))
    (hloss := fun h =>
      (measurable_quadraticLoss W (w h)).comp (weightedRadialClip_measurable W 0 r))
    (R := R) (B := Real.toNNReal (4 * r ^ 2)) (c := ENNReal.ofReal cTV)
    ENNReal.ofReal_ne_top
    (fun h hh z => quadraticLoss_weightedRadialClip_bound W hW 0 r hr (w h)
      (by simpa only [sub_zero] using hwin h hh) z)
    hP hPbar hTV
  have h2a := fixedPartition_projectedWindowRisk_le K P W w R r hW hr hwin
  have htoReal : (fixedPartitionProjectedWindowRisk K P W w R r).toReal ≤
      (fixedPartitionQuadraticWindowRisk K P W w R).toReal :=
    ENNReal.toReal_mono hfin h2a
  rw [ENNReal.toReal_ofReal hcTV] at h4
  have h4' : (fixedPartitionProjectedWindowRisk K Pbar W w R r).toReal ≤
      (fixedPartitionProjectedWindowRisk K P W w R r).toReal +
        (Real.toNNReal (4 * r ^ 2) : ℝ) * cTV := h4
  linarith [h4', htoReal]

/-- The categorical projected window risk is bounded by `4r²` (step 2b), which is
the boundedness of the sequence the finite-window lower bound speaks about. -/
theorem fixedPartition_categoricalRisk_abs_le
    {C X : Type*} [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C]
    [MeasurableSpace X] {p d n : ℕ}
    (M : Mechanism X (E d) n) (Q : C → Measure X) [∀ c, IsProbabilityMeasure (Q c)]
    (q : E p → Measure C) [∀ h, IsProbabilityMeasure (q h)]
    (W : E d →L[ℝ] E d) (w : E p → E d) {R r : ℝ}
    (hW : PositiveSemidefinite W) (hr : 0 ≤ r)
    (hwin : ∀ h : E p, ‖h‖ ≤ R → weightedNorm W (w h) ≤ r) :
    |(fixedPartitionProjectedWindowRisk (categoricalMechanism M Q) q W w R r).toReal| ≤
      (Real.toNNReal (4 * r ^ 2) : ℝ) := by
  have hb := fixedPartition_projectedWindowRisk_le_bound (categoricalMechanism M Q) q W w R r
    hW hr (fun h => inferInstance) hwin
  have htoR : (fixedPartitionProjectedWindowRisk (categoricalMechanism M Q) q W w R r).toReal ≤
      (Real.toNNReal (4 * r ^ 2) : ℝ) := by
    have hb' : fixedPartitionProjectedWindowRisk (categoricalMechanism M Q) q W w R r ≤
        (Real.toNNReal (4 * r ^ 2) : ℝ≥0∞) := by
      simpa only [ENNReal.ofReal] using hb
    have h := ENNReal.toReal_mono (ENNReal.coe_ne_top (r := Real.toNNReal (4 * r ^ 2))) hb'
    simpa only [ENNReal.coe_toReal] using h
  rw [abs_of_nonneg ENNReal.toReal_nonneg]
  exact htoR

/-! ## The named risk sequences and the assembled inequality -/

/-- `a_n`: the actual normalized window risk
`σ_n^{-2} sup_{h ∈ RK₀} E_{θ₀+σ_n h} ‖ψ̂_n − ψ(θ₀+σ_n h)‖²_W`, as a real
number.  Its `liminf` is the manuscript's `L`; the factor `σ_n^{-2}` is absorbed
by the centering `fixedPartitionCenteredMechanism` and the scaled target
`fixedPartitionWindowTarget`. -/
def fixedPartitionActualRisk {X : Type*} [MeasurableSpace X] {p d : ℕ}
    (M : (n : ℕ) → Mechanism X (E d) n) (P : (n : ℕ) → E p → Measure X)
    (W : E d →L[ℝ] E d) (ψ : E p → E d) (θ₀ : E p) (σ : ℕ → ℝ) (R : ℝ)
    (n : ℕ) : ℝ :=
  (fixedPartitionQuadraticWindowRisk (fixedPartitionCenteredMechanism (M n) (ψ θ₀) (σ n))
    (P n) W (fixedPartitionWindowTarget ψ θ₀ (σ n)) R).toReal

/-- `g_n`: the projected window risk on the **frozen** product experiment. -/
def fixedPartitionFrozenRisk {X : Type*} [MeasurableSpace X] {p d : ℕ}
    (M : (n : ℕ) → Mechanism X (E d) n) (Pbar : (n : ℕ) → E p → Measure X)
    (W : E d →L[ℝ] E d) (ψ : E p → E d) (θ₀ : E p) (σ : ℕ → ℝ) (R r : ℝ)
    (n : ℕ) : ℝ :=
  (fixedPartitionProjectedWindowRisk (fixedPartitionCenteredMechanism (M n) (ψ θ₀) (σ n))
    (Pbar n) W (fixedPartitionWindowTarget ψ θ₀ (σ n)) R r).toReal

/-- `κ_n`: the projected window risk of the **categorical** mechanism, the object
the finite-window lower bound of `lem:finite-window-count-transfer` speaks
about. -/
def fixedPartitionCategoricalRisk {C X : Type*} [Fintype C] [MeasurableSpace C]
    [MeasurableSingletonClass C] [MeasurableSpace X] {p d : ℕ}
    (M : (n : ℕ) → Mechanism X (E d) n) (Q : C → Measure X) [∀ c, IsProbabilityMeasure (Q c)]
    (q : (n : ℕ) → E p → Measure C) (W : E d →L[ℝ] E d) (ψ : E p → E d) (θ₀ : E p)
    (σ : ℕ → ℝ) (R r : ℝ) (n : ℕ) : ℝ :=
  (fixedPartitionProjectedWindowRisk
    (categoricalMechanism (fixedPartitionCenteredMechanism (M n) (ψ θ₀) (σ n)) Q) (q n) W
    (fixedPartitionWindowTarget ψ θ₀ (σ n)) R r).toReal

/-- **`eq:fixed-partition-risk-transfer`, assembled.**  The four steps above,
instantiated at the mechanism sequence `M`, the actual experiments `P` and the
frozen experiments `Pbar = cellKernel Q ∘ₘ q`, and closed through
`fixedPartition_liminf_ge_sub_of_eventually_le`:

  `mfC_𝒫^{(κ,λ)}(J;W;R) − 4r² · cTV ≤ liminf_n a_n`.

Besides the finite-window lower bound `hWindowLower`, the frozen-product
comparison `hTV` and the two finiteness conditions, everything is derived here:
`hCat` is step 3 at each `n` (`fixedPartition_categoricalRisk_eq_frozenRisk`),
`hCompare` is steps 2a/2b and 4 at each `n`
(`fixedPartition_frozenRisk_le_quadraticRisk_add`), and `hbκ` is step 2b
(`fixedPartition_categoricalRisk_abs_le`).  The constant `4r² · cTV` is the Lean
form of `A_{λ,R,J,W} ‖s₀ − s_𝒫‖_{L²(P₀)}`, with `cTV` the uniform-in-`n` window
TV bound of `lem:frozen-product-transfer` (equal to
`½ R √((1+λ)/λ) ‖s₀ − s_𝒫‖_{L²(P₀)}` up to the explicit constants there). -/
theorem fixedPartition_liminf_projectedWindowRisk_ge_sub
    {C X : Type*} [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C]
    [MeasurableSpace X] {p d : ℕ}
    (M : (n : ℕ) → Mechanism X (E d) n)
    (P Pbar : (n : ℕ) → E p → Measure X)
    (Q : C → Measure X) [∀ c, IsProbabilityMeasure (Q c)]
    (q : (n : ℕ) → E p → Measure C)
    (ψ : E p → E d) (θ₀ : E p) (W : E d →L[ℝ] E d) (σ : ℕ → ℝ) {R r : ℝ}
    (hW : PositiveSemidefinite W) (hr : 0 ≤ r)
    (hProbP : ∀ n h, IsProbabilityMeasure (P n h))
    (hProbPbar : ∀ n h, IsProbabilityMeasure (Pbar n h))
    (hProbq : ∀ n h, IsProbabilityMeasure (q n h))
    (hFrozen : ∀ n, Pbar n = fun h => cellKernel Q ∘ₘ q n h)
    (hwin : ∀ n h, ‖h‖ ≤ R → weightedNorm W (fixedPartitionWindowTarget ψ θ₀ (σ n) h) ≤ r)
    {c cTV : ℝ} (hcTV : 0 ≤ cTV)
    (hWindowLower : c ≤ liminf (fixedPartitionCategoricalRisk M Q q W ψ θ₀ σ R r) atTop)
    (hTV : ∀ᶠ n in atTop, ∀ h : E p,
      probabilityTV (iidLaw (P n h) n) (iidLaw (Pbar n h) n) ≤ ENNReal.ofReal cTV)
    (hfinA : ∀ᶠ n in atTop,
      fixedPartitionQuadraticWindowRisk (fixedPartitionCenteredMechanism (M n) (ψ θ₀) (σ n))
        (P n) W (fixedPartitionWindowTarget ψ θ₀ (σ n)) R ≠ ⊤)
    (hba : ∃ K : ℝ, ∀ᶠ n in atTop, |fixedPartitionActualRisk M P W ψ θ₀ σ R n| ≤ K) :
    c - ((Real.toNNReal (4 * r ^ 2) : ℝ) * cTV) ≤
      liminf (fixedPartitionActualRisk M P W ψ θ₀ σ R) atTop := by
  have hCat : ∀ᶠ n in atTop,
      fixedPartitionCategoricalRisk M Q q W ψ θ₀ σ R r n
        = fixedPartitionFrozenRisk M Pbar W ψ θ₀ σ R r n := by
    filter_upwards with n
    haveI : ∀ h, IsProbabilityMeasure (q n h) := hProbq n
    unfold fixedPartitionCategoricalRisk fixedPartitionFrozenRisk
    exact fixedPartition_categoricalRisk_eq_frozenRisk
      (fixedPartitionCenteredMechanism (M n) (ψ θ₀) (σ n)) (Pbar n) Q (q n) (hFrozen n)
      W (fixedPartitionWindowTarget ψ θ₀ (σ n)) R r
  have hCompare : ∀ᶠ n in atTop,
      fixedPartitionFrozenRisk M Pbar W ψ θ₀ σ R r n
        ≤ fixedPartitionActualRisk M P W ψ θ₀ σ R n
          + (Real.toNNReal (4 * r ^ 2) : ℝ) * cTV := by
    filter_upwards [hTV, hfinA] with n hTVn hfinAn
    exact fixedPartition_frozenRisk_le_quadraticRisk_add
      (fixedPartitionCenteredMechanism (M n) (ψ θ₀) (σ n)) (P n) (Pbar n) W
      (fixedPartitionWindowTarget ψ θ₀ (σ n)) hW hr (hProbP n) (hProbPbar n)
      (hwin n) hcTV hTVn hfinAn
  have hbκ : ∃ K : ℝ, ∀ᶠ n in atTop,
      |fixedPartitionCategoricalRisk M Q q W ψ θ₀ σ R r n| ≤ K := by
    refine ⟨Real.toNNReal (4 * r ^ 2), ?_⟩
    filter_upwards with n
    haveI : ∀ h, IsProbabilityMeasure (q n h) := hProbq n
    exact fixedPartition_categoricalRisk_abs_le
      (fixedPartitionCenteredMechanism (M n) (ψ θ₀) (σ n)) Q (q n) W
      (fixedPartitionWindowTarget ψ θ₀ (σ n)) hW hr (hwin n)
  exact fixedPartition_liminf_ge_sub_of_eventually_le hWindowLower hCat hCompare hbκ hba

/-! ## The fixed-target bridge to `lem:finite-window-count-transfer`

`lem:finite-window-count-transfer` bounds from below the window risk taken at the
**fixed** target `J`, while `fixedPartitionCategoricalRisk` above takes the
`n`-dependent target `w_n(h) = σ_n^{-1}(ψ(θ₀ + σ_n h) − ψ(θ₀))` of
`eq:fixed-partition-risk-transfer`.  The manuscript bridges the two in step 2 of
its proof ("uniform differentiability on the compact set `R K₀` gives
`w_n(h) → J h` uniformly"): on the projected output `clip_r z` the two quadratic
losses differ by at most `η_n = 2(2A)δ_n + δ_n²`, and `η_n` is consumed by
`fixedPartition_liminf_le_liminf_of_le_add`.  **`η_n` appears in no conclusion**:
it vanishes inside the `liminf` and the right-hand side of
`eq:fixed-partition-risk-transfer` stays the clean `c − 4r²·cTV`.

The consumption interface is `hWindowLowerJ`: the finite-window lower bound
stated at the fixed target, i.e. the literal conclusion shape of
`finiteWindow_value_le_liminf_of_outputTendsto`
(`LowerBounds/DP/FiniteWindowCountTransfer.lean`) once its
`finiteWindowSupRisk` is identified with `fixedPartitionFixedTargetCategoricalRisk`
(three glue steps: `⨆ h ∈ H` versus the subtype binder, the `ProbabilityMeasure`
coercion, and `fixedPartition_toReal_liminf_le_liminf_toReal`).

The old `hWindowLower` shape is **kept** (it is the one the assembly
`fixedPartition_liminf_projectedWindowRisk_ge_sub` consumes), and
`fixedPartition_liminf_categoricalRisk_ge_of_fixedTarget` derives it from
`hWindowLowerJ`.  Assumption bookkeeping: the derivation replaces `hwin`
(the projection-radius membership) by its two manuscript premises,
`‖J h‖_W < r` (the closed `W`-ball has `{J h}` in its **interior**) and
`sup_h ‖w_n(h) − J h‖_W → 0` (uniform differentiability on `R K₀`), and *derives*
`hwin` from them (`fixedPartition_windowTarget_mem_ball`). -/

/-- **Local copy of `continuous_weightedRadialClip`.**  The original is
`UpperBounds/DP/CountChannelReleaseRisk.lean-420`; the architecture
whitelist does not let `LowerBounds/**` import `UpperBounds/**`, and only
`weightedNorm_continuous` (`PrivateStatistics/Risk/Minimax.lean`) is shared, so
the two-step argument (`radialClipFactor ρ = ρ / max · ρ`, then composition) is
repeated here. -/
theorem fixedPartition_continuous_weightedRadialClip {d : ℕ} (W : E d →L[ℝ] E d)
    (θ₀ : E d) {ρ : ℝ} (hρ : 0 < ρ) : Continuous (weightedRadialClip W θ₀ ρ) := by
  have hfac : radialClipFactor ρ = fun t : ℝ => ρ / max t ρ := by
    funext t
    unfold radialClipFactor
    by_cases h : t ≤ ρ
    · rw [if_pos h, max_eq_right h]
      exact (div_self hρ.ne').symm
    · rw [if_neg h, max_eq_left (le_of_not_ge h)]
  have hq : Continuous (fun z : E d => weightedNorm W (z - θ₀)) :=
    (weightedNorm_continuous W).comp (continuous_id.sub continuous_const)
  have hfac_cont : Continuous (radialClipFactor ρ) := by
    rw [hfac]
    exact continuous_const.div (continuous_id.max continuous_const)
      (fun t => (lt_of_lt_of_le hρ (le_max_right t ρ)).ne')
  have h1 : Continuous (fun z : E d => radialClipFactor ρ (weightedNorm W (z - θ₀))) :=
    hfac_cont.comp hq
  have hgoal : (fun z : E d =>
      θ₀ + radialClipFactor ρ (weightedNorm W (z - θ₀)) • (z - θ₀)) =
      weightedRadialClip W θ₀ ρ := rfl
  rw [← hgoal]
  exact continuous_const.add (h1.smul (continuous_id.sub continuous_const))

/-- **The `o(1)` bridge, pointwise.**  Two quadratic losses on the `W`-ball of
radius `A` whose targets are `δ`-close differ by at most `2(2A)δ + δ²`.  With
`s = J h`, `t = w_n(h)`, `A = r + √‖W‖‖J‖R` and `δ = δ_n` this is the
manuscript's "uniform differentiability on `RK₀` gives `w_n(h) → J h`
uniformly".  Proved through the Gram factor of `W`
(`positiveSemidefinite_exists_gram`), so singular `W` is covered. -/
theorem fixedPartition_quadratic_difference {d : ℕ} (W : E d →L[ℝ] E d)
    (hW : PositiveSemidefinite W) (u s t : E d) {A δ : ℝ} (hδ : 0 ≤ δ)
    (hu : weightedNorm W u ≤ A) (hs : weightedNorm W s ≤ A)
    (hst : weightedNorm W (s - t) ≤ δ) :
    |⟪u - t, W (u - t)⟫ - ⟪u - s, W (u - s)⟫| ≤ 2 * (2 * A) * δ + δ ^ 2 := by
  obtain ⟨Q, rfl⟩ := positiveSemidefinite_exists_gram hW
  simp only [gram_inner, weightedNorm_gram, real_inner_self_eq_norm_sq] at hu hs hst ⊢
  have hA0 : 0 ≤ A := le_trans (norm_nonneg (Q u)) hu
  have hdecomp : Q (u - t) = Q (u - s) + Q (s - t) := by
    rw [← map_add]
    congr 1
    abel
  have hA2 : ‖Q (u - s)‖ ≤ 2 * A := by
    rw [map_sub]
    linarith [norm_sub_le (Q u) (Q s)]
  have hb : ‖Q (s - t)‖ ≤ δ := hst
  have hmul : ‖Q (u - s)‖ * ‖Q (s - t)‖ ≤ 2 * A * δ :=
    mul_le_mul hA2 hb (norm_nonneg _) (by linarith)
  have hb2 : ‖Q (s - t)‖ ^ 2 ≤ δ ^ 2 := by
    nlinarith [norm_nonneg (Q (s - t)), hb, hδ]
  have hi := abs_le.mp (abs_real_inner_le_norm (Q (u - s)) (Q (s - t)))
  rw [hdecomp, norm_add_sq_real, abs_le]
  constructor <;> nlinarith [hi.1, hi.2, hmul, hb2]

/-- `IsBoundedUnder (· ≥ ·)` from an eventual absolute bound. -/
theorem fixedPartition_isBoundedUnder_of_abs_le {u : ℕ → ℝ} {M : ℝ}
    (h : ∀ᶠ n in atTop, |u n| ≤ M) : IsBoundedUnder (· ≥ ·) atTop u := by
  refine ⟨-M, ?_⟩
  rw [Filter.eventually_map]
  filter_upwards [h] with n hn
  rw [abs_le] at hn
  exact hn.1

/-- `IsCoboundedUnder (· ≥ ·)` from an eventual absolute bound. -/
theorem fixedPartition_isCoboundedUnder_of_abs_le {u : ℕ → ℝ} {M : ℝ}
    (h : ∀ᶠ n in atTop, |u n| ≤ M) : IsCoboundedUnder (· ≥ ·) atTop u := by
  refine ⟨M, fun b hb => ?_⟩
  rw [Filter.eventually_map] at hb
  obtain ⟨m, _, hmM⟩ := (hb.and h).exists
  rw [abs_le] at hmM
  linarith [hmM.2]

/-- **Sup shift.**  A pointwise `η`-error between two families of real risks
shifts the window supremum by at most `η`. -/
theorem fixedPartition_iSup_sub_le {ι : Type*} [Nonempty ι] {a b : ι → ℝ} {η : ℝ}
    (ha : BddAbove (Set.range a)) (h : ∀ i, b i - η ≤ a i) :
    (⨆ i, b i) - η ≤ ⨆ i, a i := by
  have h1 : (⨆ i, b i) ≤ (⨆ i, a i) + η := by
    refine ciSup_le fun i => ?_
    linarith [le_ciSup ha i, h i]
  linarith

/-- **`liminf` comparison with a vanishing error.**  This is where `η_n` lives
and dies: it is consumed here and appears in no conclusion. -/
theorem fixedPartition_liminf_le_liminf_of_le_add {a b η : ℕ → ℝ} {M : ℝ}
    (ha : ∀ᶠ n in atTop, |a n| ≤ M) (hb : ∀ᶠ n in atTop, |b n| ≤ M)
    (h : ∀ᶠ n in atTop, b n - η n ≤ a n) (hη : Tendsto η atTop (𝓝 0)) :
    liminf b atTop ≤ liminf a atTop := by
  have hacob := fixedPartition_isCoboundedUnder_of_abs_le ha
  have habdd := fixedPartition_isBoundedUnder_of_abs_le ha
  have hbcob := fixedPartition_isCoboundedUnder_of_abs_le hb
  have hbbdd := fixedPartition_isBoundedUnder_of_abs_le hb
  refine (Filter.le_liminf_iff' (f := atTop) (u := a) (x := liminf b atTop) hacob habdd).mpr ?_
  intro y hy
  set y' : ℝ := (y + liminf b atTop) / 2 with hy'def
  have hylt : y' < liminf b atTop := by rw [hy'def]; linarith
  have h1 : ∀ᶠ n in atTop, y' ≤ b n :=
    (Filter.le_liminf_iff' (f := atTop) (u := b) (x := liminf b atTop) hbcob hbbdd).mp
      le_rfl y' hylt
  have h2 : ∀ᶠ n in atTop, η n < y' - y := (tendsto_order.1 hη).2 (y' - y) (by rw [hy'def]; linarith)
  filter_upwards [h1, h2, h] with n hn1 hn2 hn3
  linarith [hn3]

/-- **`ℝ≥0∞ → ℝ` for the `liminf`.** For an eventually bounded
`ℝ≥0∞`-valued sequence the real `liminf` is at least the `toReal` of the
`ℝ≥0∞` `liminf`.  This is the direction consumed when the `ℝ≥0∞` conclusion of
`lem:finite-window-count-transfer` is turned into the real-valued interface
`hWindowLowerJ`; the reverse inequality is not needed and would require a
separate `iInf_lt_iff` argument. -/
theorem fixedPartition_toReal_liminf_le_liminf_toReal {u : ℕ → ℝ≥0∞} {B : ℝ≥0}
    (hB : ∀ᶠ n in atTop, u n ≤ B) :
    (liminf u atTop).toReal ≤ liminf (fun n => (u n).toReal) atTop := by
  have hlimB : liminf u atTop ≤ (B : ℝ≥0∞) := by
    have h := Filter.liminf_le_liminf (f := atTop) (u := u) (v := fun _ : ℕ => (B : ℝ≥0∞)) hB
      ⟨0, by filter_upwards with n; exact zero_le⟩
      ⟨B, fun a ha => by
        obtain ⟨N, hN⟩ := eventually_atTop.1 ha
        exact hN N le_rfl⟩
    rwa [Filter.liminf_const] at h
  have hbdd : ∀ᶠ n in atTop, |(u n).toReal| ≤ (B : ℝ) := by
    filter_upwards [hB] with n hn
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono ENNReal.coe_ne_top hn
  have hcobU : IsCoboundedUnder (· ≥ ·) atTop u :=
    ⟨B, fun a ha => by
      obtain ⟨N, hN⟩ := eventually_atTop.1 ha
      obtain ⟨N', hN'⟩ := eventually_atTop.1 hB
      exact le_trans (hN (max N N') (le_max_left N N')) (hN' (max N N') (le_max_right N N'))⟩
  have hbddU : IsBoundedUnder (· ≥ ·) atTop u := ⟨0, by filter_upwards with n; exact zero_le⟩
  refine (Filter.le_liminf_iff' (f := atTop) (u := fun n => (u n).toReal)
    (x := (liminf u atTop).toReal)
    (fixedPartition_isCoboundedUnder_of_abs_le hbdd)
    (fixedPartition_isBoundedUnder_of_abs_le hbdd)).mpr ?_
  intro y hy
  rcases lt_or_ge y 0 with hy0 | hy0
  · filter_upwards with n
    linarith [ENNReal.toReal_nonneg (a := u n), hy0]
  · set y₁ : ℝ := (y + (liminf u atTop).toReal) / 2 with hy₁
    have hylt₁ : y < y₁ := by rw [hy₁]; linarith
    have hy₁lt : y₁ < (liminf u atTop).toReal := by rw [hy₁]; linarith
    have hfin : liminf u atTop ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hlimB ENNReal.coe_lt_top)
    have hpos : 0 < (liminf u atTop).toReal := by linarith
    have hofR : ENNReal.ofReal y₁ ≤ ENNReal.ofReal (liminf u atTop).toReal :=
      (ENNReal.ofReal_le_ofReal_iff hpos.le).mpr hy₁lt.le
    have hof : ENNReal.ofReal y₁ ≤ liminf u atTop := by
      rwa [ENNReal.ofReal_toReal hfin] at hofR
    have hltR : ENNReal.ofReal y < ENNReal.ofReal (liminf u atTop).toReal :=
      (ENNReal.ofReal_lt_ofReal_iff hpos).mpr (lt_trans hylt₁ hy₁lt)
    have hlt : ENNReal.ofReal y < liminf u atTop := by
      rwa [ENNReal.ofReal_toReal hfin] at hltR
    have h1 : ∀ᶠ n in atTop, ENNReal.ofReal y ≤ u n :=
      (Filter.le_liminf_iff' (f := atTop) (u := u) (x := liminf u atTop) hcobU hbddU).mp
        le_rfl (ENNReal.ofReal y) hlt
    filter_upwards [h1, hB] with n hn1 hn2
    calc y = (ENNReal.ofReal y).toReal := (ENNReal.toReal_ofReal hy0).symm
      _ ≤ (u n).toReal :=
          ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.coe_ne_top hn2) hn1

end FormalDP

/-! ## The consumption interface `hWindowLowerJ` and the bridge

`hWindowLowerJ` is the finite-window lower bound taken at the **fixed** target
`J`, i.e. the shape `finiteWindow_value_le_liminf_of_outputTendsto`
(`LowerBounds/DP/FiniteWindowCountTransfer.lean`) delivers.  The bridge
`fixedPartition_liminf_categoricalRisk_ge_of_fixedTarget` turns it into the old
`hWindowLower`, which is what the assembly above consumes; `η_n` lives only in
`fixedPartition_liminf_le_liminf_of_le_add` and in no conclusion. -/

namespace FormalDP

/-- **The fixed-target window risk, as a real sequence.**  This is the
`liminf` object of `hWindowLowerJ`; it is the `⨆ h ∈ R K₀` of the *projected*
output risk at the **fixed** target `J h`, i.e. exactly
`finiteWindowSupRisk (fun h z => quadraticLoss W (J h) (clip_r z)) out H`
of `lem:finite-window-count-transfer` after `.toReal` (see
`fixedPartition_toReal_liminf_le_liminf_toReal` for that step). -/
def fixedPartitionFixedTargetCategoricalRisk {C X : Type*} [Fintype C] [MeasurableSpace C]
    [MeasurableSingletonClass C] [MeasurableSpace X] {p d : ℕ}
    (M : (n : ℕ) → Mechanism X (E d) n) (Q : C → Measure X) [∀ c, IsProbabilityMeasure (Q c)]
    (q : (n : ℕ) → E p → Measure C) (W : E d →L[ℝ] E d) (J : E p → E d) (ψ : E p → E d)
    (θ₀ : E p) (σ : ℕ → ℝ) (R r : ℝ) (n : ℕ) : ℝ :=
  (fixedPartitionProjectedWindowRisk
    (categoricalMechanism (fixedPartitionCenteredMechanism (M n) (ψ θ₀) (σ n)) Q) (q n) W
    J R r).toReal

/-- **`hwin` is derived, not assumed.**  If the target `J` is strictly inside
the `W`-ball (`‖J h‖_W + δ ≤ r`, the manuscript's "the closed `W`-ball has
`{J h}` in its interior") and the moving target is `δ`-close to it, then the
moving target is inside the ball.  This replaces the hypothesis `hwin` of
`fixedPartition_liminf_projectedWindowRisk_ge_sub`. -/
theorem fixedPartition_windowTarget_mem_ball {p d : ℕ} (W : E d →L[ℝ] E d)
    (hW : PositiveSemidefinite W) {v J : E p → E d} {R r δ : ℝ}
    (hclose : ∀ h : E p, ‖h‖ ≤ R → weightedNorm W (J h - v h) ≤ δ)
    (hJ : ∀ h : E p, ‖h‖ ≤ R → weightedNorm W (J h) + δ ≤ r) :
    ∀ h : E p, ‖h‖ ≤ R → weightedNorm W (v h) ≤ r := by
  intro h hh
  have hsym : weightedNorm W (v h - J h) = weightedNorm W (J h - v h) := by
    rw [show v h - J h = -(J h - v h) by abel, weightedNorm_even]
  have h1 : weightedNorm W (v h) ≤ weightedNorm W (v h - J h) + weightedNorm W (J h) := by
    have h := weightedNorm_triangle W hW (v h - J h) (J h)
    rwa [sub_add_cancel] at h
  have h2 : weightedNorm W (v h - J h) ≤ δ := hsym ▸ hclose h hh
  linarith [h1, h2, hJ h hh]

/-- **Per-`n` bridge, at the level of the window supremum.**  Swapping the
target `w` for the fixed target `J` changes the projected window risk by at most
`2(2A)δ + δ²`, where `A` bounds `r` and `‖J h‖_W` on the window. -/
theorem fixedPartition_projectedWindowRisk_sub_le
    {X : Type*} [MeasurableSpace X] {p d n : ℕ}
    (K : Mechanism X (E d) n) (P : E p → Measure X) (W : E d →L[ℝ] E d)
    (hW : PositiveSemidefinite W) (J w : E p → E d) {R r A δ : ℝ}
    (hR : 0 ≤ R) (hr : 0 ≤ r) (hrA : r ≤ A) (hδ0 : 0 ≤ δ)
    (hP : ∀ h : E p, IsProbabilityMeasure (P h))
    (hJR : ∀ h : E p, ‖h‖ ≤ R → weightedNorm W (J h) ≤ r)
    (hwR : ∀ h : E p, ‖h‖ ≤ R → weightedNorm W (w h) ≤ r)
    (hJA : ∀ h : E p, ‖h‖ ≤ R → weightedNorm W (J h) ≤ A)
    (hcl : ∀ h : E p, ‖h‖ ≤ R → weightedNorm W (J h - w h) ≤ δ) :
    (fixedPartitionProjectedWindowRisk K P W J R r).toReal - (2 * (2 * A) * δ + δ ^ 2) ≤
      (fixedPartitionProjectedWindowRisk K P W w R r).toReal := by
  haveI hne : Nonempty {h : E p // ‖h‖ ≤ R} := ⟨⟨0, by simpa using hR⟩⟩
  set η : ℝ := 2 * (2 * A) * δ + δ ^ 2 with hη
  have hA0 : 0 ≤ A := le_trans (weightedNorm_nonneg W (J 0)) (hJA 0 (by simpa using hR))
  have hη0 : 0 ≤ η := by rw [hη]; positivity
  have hbnd (t : E p → E d) (ht : ∀ h : E p, ‖h‖ ≤ R → weightedNorm W (t h) ≤ r)
      (h : E p) (hh : ‖h‖ ≤ R) : mechanismRisk K (iidLaw (P h) n)
        (fun z => quadraticLoss W (t h) (weightedRadialClip W 0 r z)) ≤
        (Real.toNNReal (4 * r ^ 2) : ℝ≥0∞) :=
    mechanismRisk_le_bound K (iidLaw (P h) n) _ _
      (fun z => quadraticLoss_weightedRadialClip_bound W hW 0 r hr (t h)
        (by simpa only [sub_zero] using ht h hh) z)
  have hsup (t : E p → E d) (ht : ∀ h : E p, ‖h‖ ≤ R → weightedNorm W (t h) ≤ r) :
      (fixedPartitionProjectedWindowRisk K P W t R r).toReal
        = ⨆ h : {h : E p // ‖h‖ ≤ R},
            (mechanismRisk K (iidLaw (P h.val) n)
              (fun z => quadraticLoss W (t h.val) (weightedRadialClip W 0 r z))).toReal := by
    unfold fixedPartitionProjectedWindowRisk fixedPartitionWindowRisk
    rw [ENNReal.toReal_iSup]
    intro h
    exact ne_top_of_le_ne_top ENNReal.coe_ne_top (hbnd t ht h.val h.property)
  rw [hsup J hJR, hsup w hwR]
  refine fixedPartition_iSup_sub_le ?_ ?_
  · refine ⟨(Real.toNNReal (4 * r ^ 2) : ℝ), ?_⟩
    rintro y ⟨h, rfl⟩
    exact ENNReal.toReal_mono ENNReal.coe_ne_top (hbnd w hwR h.val h.property)
  · intro h
    haveI := hP h.val
    set lJ : E d → ℝ≥0∞ := fun z => quadraticLoss W (J h.val) (weightedRadialClip W 0 r z) with hlJ
    set lw : E d → ℝ≥0∞ := fun z => quadraticLoss W (w h.val) (weightedRadialClip W 0 r z) with hlw
    have hJfin : mechanismRisk K (iidLaw (P h.val) n) lJ ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.coe_ne_top (hbnd J hJR h.val h.property)
    have hwfin : mechanismRisk K (iidLaw (P h.val) n) lw ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.coe_ne_top (hbnd w hwR h.val h.property)
    have hptJ : ∀ z, (lJ z).toReal =
        ⟪weightedRadialClip W 0 r z - J h.val, W (weightedRadialClip W 0 r z - J h.val)⟫ := by
      intro z
      rw [hlJ]
      exact ENNReal.toReal_ofReal (hW.2 _)
    have hptw : ∀ z, (lw z).toReal =
        ⟪weightedRadialClip W 0 r z - w h.val, W (weightedRadialClip W 0 r z - w h.val)⟫ := by
      intro z
      rw [hlw]
      exact ENNReal.toReal_ofReal (hW.2 _)
    have hpoint : ∀ z, lJ z ≤ lw z + ENNReal.ofReal η := by
      intro z
      have hq := fixedPartition_quadratic_difference W hW (weightedRadialClip W 0 r z)
        (J h.val) (w h.val) hδ0
        (le_trans (by simpa only [sub_zero] using weightedRadialClip_radius W hW 0 r hr z) hrA)
        (hJA h.val h.property) (hcl h.val h.property)
      have h1 : (lJ z).toReal ≤ (lw z).toReal + η := by
        rw [hptJ z, hptw z]
        linarith [(abs_le.mp hq).1]
      have hJz : lJ z ≠ ⊤ :=
        ne_top_of_le_ne_top (ENNReal.coe_ne_top (r := Real.toNNReal (4 * r ^ 2)))
          (quadraticLoss_weightedRadialClip_bound W hW 0 r hr (J h.val)
            (by simpa only [sub_zero] using hJR h.val h.property) z)
      have hwz : lw z ≠ ⊤ :=
        ne_top_of_le_ne_top (ENNReal.coe_ne_top (r := Real.toNNReal (4 * r ^ 2)))
          (quadraticLoss_weightedRadialClip_bound W hW 0 r hr (w h.val)
            (by simpa only [sub_zero] using hwR h.val h.property) z)
      calc lJ z = ENNReal.ofReal (lJ z).toReal := (ENNReal.ofReal_toReal hJz).symm
        _ ≤ ENNReal.ofReal ((lw z).toReal + η) := ENNReal.ofReal_le_ofReal h1
        _ = ENNReal.ofReal (lw z).toReal + ENNReal.ofReal η :=
            ENNReal.ofReal_add ENNReal.toReal_nonneg hη0
        _ = lw z + ENNReal.ofReal η := by rw [ENNReal.ofReal_toReal hwz]
    have hinner : ∀ S : Dataset X n, ∫⁻ z, lJ z ∂K.kernel S ≤
        ∫⁻ z, lw z ∂K.kernel S + ENNReal.ofReal η := by
      intro S
      calc ∫⁻ z, lJ z ∂K.kernel S
          ≤ ∫⁻ z, lw z + ENNReal.ofReal η ∂K.kernel S := lintegral_mono hpoint
        _ = ∫⁻ z, lw z ∂K.kernel S + ENNReal.ofReal η := by
            rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    have hmono : mechanismRisk K (iidLaw (P h.val) n) lJ ≤
        mechanismRisk K (iidLaw (P h.val) n) lw + ENNReal.ofReal η := by
      unfold mechanismRisk
      calc ∫⁻ S, ∫⁻ z, lJ z ∂K.kernel S ∂iidLaw (P h.val) n
          ≤ ∫⁻ S, (∫⁻ z, lw z ∂K.kernel S + ENNReal.ofReal η) ∂iidLaw (P h.val) n :=
            lintegral_mono hinner
        _ = ∫⁻ S, ∫⁻ z, lw z ∂K.kernel S ∂iidLaw (P h.val) n + ENNReal.ofReal η := by
            rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    have hfinadd : mechanismRisk K (iidLaw (P h.val) n) lw + ENNReal.ofReal η ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨hwfin, ENNReal.ofReal_ne_top⟩
    have hmain : (mechanismRisk K (iidLaw (P h.val) n) lJ).toReal ≤
        (mechanismRisk K (iidLaw (P h.val) n) lw).toReal + η := by
      calc (mechanismRisk K (iidLaw (P h.val) n) lJ).toReal
          ≤ (mechanismRisk K (iidLaw (P h.val) n) lw + ENNReal.ofReal η).toReal :=
            ENNReal.toReal_mono hfinadd hmono
        _ = (mechanismRisk K (iidLaw (P h.val) n) lw).toReal + η := by
            rw [ENNReal.toReal_add hwfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hη0]
    linarith [hmain]

/-- **Per-`n` bridge at the named sequences.**  The `n`-th fixed-target risk is
at most the `n`-th moving-target risk plus `η_n`. -/
theorem fixedPartition_categoricalRisk_fixedTarget_sub_le
    {C X : Type*} [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C]
    [MeasurableSpace X] {p d : ℕ}
    (M : (n : ℕ) → Mechanism X (E d) n) (Q : C → Measure X) [∀ c, IsProbabilityMeasure (Q c)]
    (q : (n : ℕ) → E p → Measure C) (W : E d →L[ℝ] E d) (J : E p → E d) (ψ : E p → E d)
    (θ₀ : E p) (σ : ℕ → ℝ) (n : ℕ) {R r A δ : ℝ}
    (hW : PositiveSemidefinite W) (hR : 0 ≤ R) (hr : 0 ≤ r) (hrA : r ≤ A) (hδ0 : 0 ≤ δ)
    (hProbq : ∀ h, IsProbabilityMeasure (q n h))
    (hJR : ∀ h : E p, ‖h‖ ≤ R → weightedNorm W (J h) ≤ r)
    (hwR : ∀ h : E p, ‖h‖ ≤ R → weightedNorm W (fixedPartitionWindowTarget ψ θ₀ (σ n) h) ≤ r)
    (hJA : ∀ h : E p, ‖h‖ ≤ R → weightedNorm W (J h) ≤ A)
    (hcl : ∀ h : E p, ‖h‖ ≤ R → weightedNorm W (J h - fixedPartitionWindowTarget ψ θ₀ (σ n) h) ≤ δ) :
    fixedPartitionFixedTargetCategoricalRisk M Q q W J ψ θ₀ σ R r n - (2 * (2 * A) * δ + δ ^ 2) ≤
      fixedPartitionCategoricalRisk M Q q W ψ θ₀ σ R r n := by
  haveI := hProbq
  exact fixedPartition_projectedWindowRisk_sub_le
    (categoricalMechanism (fixedPartitionCenteredMechanism (M n) (ψ θ₀) (σ n)) Q) (q n) W
    hW J (fixedPartitionWindowTarget ψ θ₀ (σ n)) hR hr hrA hδ0 (fun _ => inferInstance)
    hJR hwR hJA hcl

/-- The fixed-target sequence is bounded by `4r²`, exactly as the moving-target
one; this is the boundedness consumed by
`fixedPartition_liminf_le_liminf_of_le_add`. -/
theorem fixedPartition_fixedTargetCategoricalRisk_abs_le
    {C X : Type*} [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C]
    [MeasurableSpace X] {p d : ℕ}
    (M : (n : ℕ) → Mechanism X (E d) n) (Q : C → Measure X) [∀ c, IsProbabilityMeasure (Q c)]
    (q : (n : ℕ) → E p → Measure C) (W : E d →L[ℝ] E d) (J : E p → E d) (ψ : E p → E d)
    (θ₀ : E p) (σ : ℕ → ℝ) {R r : ℝ}
    (hW : PositiveSemidefinite W) (hr : 0 ≤ r)
    (hProbq : ∀ n h, IsProbabilityMeasure (q n h))
    (hJR : ∀ h : E p, ‖h‖ ≤ R → weightedNorm W (J h) ≤ r) (n : ℕ) :
    |fixedPartitionFixedTargetCategoricalRisk M Q q W J ψ θ₀ σ R r n| ≤
      (Real.toNNReal (4 * r ^ 2) : ℝ) := by
  haveI : ∀ h, IsProbabilityMeasure (q n h) := hProbq n
  have hb := fixedPartition_projectedWindowRisk_le_bound
    (categoricalMechanism (fixedPartitionCenteredMechanism (M n) (ψ θ₀) (σ n)) Q) (q n) W
    J R r hW hr (fun _ => inferInstance) hJR
  unfold fixedPartitionFixedTargetCategoricalRisk
  rw [abs_of_nonneg ENNReal.toReal_nonneg]
  have hb' : fixedPartitionProjectedWindowRisk
      (categoricalMechanism (fixedPartitionCenteredMechanism (M n) (ψ θ₀) (σ n)) Q) (q n) W
      J R r ≤ (Real.toNNReal (4 * r ^ 2) : ℝ≥0∞) := by
    simpa only [ENNReal.ofReal] using hb
  exact ENNReal.toReal_mono (ENNReal.coe_ne_top (r := Real.toNNReal (4 * r ^ 2))) hb'

/-- **The bridge.**  From the fixed-target finite-window lower bound
`hWindowLowerJ` (the shape `lem:finite-window-count-transfer` supplies) and the
two manuscript premises — `hmargin` (the closed `W`-ball has `{J h : h ∈ R K₀}`
in its **interior**, with uniform margin `ε`; for the compact window this is
equivalent to `‖J h‖_W < r` on `R K₀`) and `sup_h ‖w_n(h) − J h‖_W → 0` — we get
the moving-target `hWindowLower` consumed by the assembly.  The error `η_n`
vanishes and is used only by `fixedPartition_liminf_le_liminf_of_le_add`.

Assumption bookkeeping: this derivation **replaces** the hypothesis `hwin` of
`fixedPartition_liminf_projectedWindowRisk_ge_sub` by the two premises above and
recovers `hwin` as `fixedPartition_windowTarget_mem_ball`, so the hypothesis
count does not increase. -/
theorem fixedPartition_liminf_categoricalRisk_ge_of_fixedTarget
    {C X : Type*} [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C]
    [MeasurableSpace X] {p d : ℕ}
    (M : (n : ℕ) → Mechanism X (E d) n) (Q : C → Measure X) [∀ c, IsProbabilityMeasure (Q c)]
    (q : (n : ℕ) → E p → Measure C) (ψ : E p → E d) (θ₀ : E p)
    (W : E d →L[ℝ] E d) (J : E p →L[ℝ] E d) (σ : ℕ → ℝ) {R r : ℝ}
    (hW : PositiveSemidefinite W) (hR : 0 ≤ R) (hr : 0 ≤ r)
    (hProbq : ∀ n h, IsProbabilityMeasure (q n h))
    (hmargin : ∃ ε : ℝ, 0 < ε ∧ ∀ h : E p, ‖h‖ ≤ R → weightedNorm W (J h) + ε ≤ r)
    {δ : ℕ → ℝ} (hδ0 : ∀ n, 0 ≤ δ n) (hδ : Tendsto δ atTop (𝓝 0))
    (hclose : ∀ᶠ n in atTop, ∀ h : E p, ‖h‖ ≤ R →
      weightedNorm W (J h - fixedPartitionWindowTarget ψ θ₀ (σ n) h) ≤ δ n)
    {cJ : ℝ}
    (hWindowLowerJ : cJ ≤ liminf
      (fixedPartitionFixedTargetCategoricalRisk M Q q W (⇑J) ψ θ₀ σ R r) atTop) :
    cJ ≤ liminf (fixedPartitionCategoricalRisk M Q q W ψ θ₀ σ R r) atTop := by
  set A : ℝ := r + Real.sqrt ‖W‖ * ‖J‖ * R with hA
  obtain ⟨ε, hεpos, hmargin⟩ := hmargin
  have hA0 : 0 ≤ A := by
    rw [hA]
    have := mul_nonneg (mul_nonneg (Real.sqrt_nonneg ‖W‖) (norm_nonneg J)) hR
    linarith
  have hrA : r ≤ A := by
    rw [hA]
    have := mul_nonneg (mul_nonneg (Real.sqrt_nonneg ‖W‖) (norm_nonneg J)) hR
    linarith
  have hJA : ∀ h : E p, ‖h‖ ≤ R → weightedNorm W (J h) ≤ A := by
    intro h hh
    calc weightedNorm W (J h) ≤ Real.sqrt ‖W‖ * ‖J h‖ := weightedNorm_le_opNorm W _
      _ ≤ Real.sqrt ‖W‖ * (‖J‖ * ‖h‖) :=
          mul_le_mul_of_nonneg_left (J.le_opNorm h) (Real.sqrt_nonneg ‖W‖)
      _ ≤ Real.sqrt ‖W‖ * (‖J‖ * R) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (norm_nonneg J))
            (Real.sqrt_nonneg ‖W‖)
      _ ≤ A := by rw [hA]; linarith
  have hJR : ∀ h : E p, ‖h‖ ≤ R → weightedNorm W (J h) ≤ r := fun h hh =>
    le_trans (le_add_of_nonneg_right hεpos.le) (hmargin h hh)
  have hδε : ∀ᶠ n in atTop, δ n ≤ ε :=
    ((tendsto_order.1 hδ).2 ε hεpos).mono fun n hn => hn.le
  have hball : ∀ᶠ n in atTop, ∀ h : E p, ‖h‖ ≤ R →
      weightedNorm W (fixedPartitionWindowTarget ψ θ₀ (σ n) h) ≤ r := by
    filter_upwards [hclose, hδε] with n hn hne
    refine fixedPartition_windowTarget_mem_ball W hW (R := R) (r := r) (δ := δ n) hn ?_
    intro h hh
    linarith [hmargin h hh, hδ0 n, hne]
  set η : ℕ → ℝ := fun n => 2 * (2 * A) * δ n + δ n ^ 2 with hη
  have hη0 : ∀ n, 0 ≤ η n := by
    intro n
    rw [hη]
    have := mul_nonneg hA0 (hδ0 n)
    nlinarith [sq_nonneg (δ n)]
  have hηtend : Tendsto η atTop (𝓝 0) := by
    rw [hη]
    have h2 : Tendsto (fun n => 2 * (2 * A) * δ n) atTop (𝓝 (2 * (2 * A) * 0)) :=
      tendsto_const_nhds.mul hδ
    have h3 : Tendsto (fun n => δ n ^ 2) atTop (𝓝 (0 ^ 2)) := hδ.pow 2
    simpa using h2.add h3
  have hbmov : ∀ᶠ n in atTop, |fixedPartitionCategoricalRisk M Q q W ψ θ₀ σ R r n| ≤
      (Real.toNNReal (4 * r ^ 2) : ℝ) := by
    filter_upwards [hball] with n hn
    exact fixedPartition_categoricalRisk_abs_le
      (fixedPartitionCenteredMechanism (M n) (ψ θ₀) (σ n)) Q (q n) W
      (fixedPartitionWindowTarget ψ θ₀ (σ n)) hW hr hn
  have hper : ∀ᶠ n in atTop,
      fixedPartitionFixedTargetCategoricalRisk M Q q W (⇑J) ψ θ₀ σ R r n - η n ≤
        fixedPartitionCategoricalRisk M Q q W ψ θ₀ σ R r n := by
    filter_upwards [hball, hclose] with n hn hnc
    exact fixedPartition_categoricalRisk_fixedTarget_sub_le M Q q W (⇑J) ψ θ₀ σ n hW hR hr hrA
      (hδ0 n) (hProbq n) hJR hn hJA hnc
  exact le_trans hWindowLowerJ (fixedPartition_liminf_le_liminf_of_le_add hbmov
    (Filter.Eventually.of_forall fun n =>
      fixedPartition_fixedTargetCategoricalRisk_abs_le M Q q W (⇑J) ψ θ₀ σ hW hr hProbq hJR n)
    hper hηtend)

end FormalDP

namespace FormalDP

/-- Supply `hWindowLowerJ` from an actual differentiable categorical model and
a globally private original mechanism. Reconstruction, centering and projection
are all performed on that same mechanism. The extended lower bound does not
require a bounded target or a finite original risk. -/
theorem fixedPartition_fixedTarget_extended_lower_of_model
    {X : Type*} [MeasurableSpace X] {p k d : ℕ}
    (q : E p → CategoricalParameter k) (θ₀ : E p) (B : E p →L[ℝ] E k)
    (hq : HasFDerivAt (fun θ => (q θ).val) B θ₀)
    (M : ∀ n, Mechanism X (E d) n)
    (Q : Option (Fin k) → Measure X) [∀ c, IsProbabilityMeasure (Q c)]
    (ψ : E p → E d) (σ : ℕ → ℝ) (J : E p → E d)
    (W : E d →L[ℝ] E d) (hW : PositiveDefinite W) (R r : ℝ)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {lam κ : ℝ} (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam))
    (hk : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ)) :
    dpExpandingWindowValue κ
      (fun h => (countStateLimitLaw (categoricalCountCovarianceFactor (q θ₀))
        lam (Real.sqrt (1 + lam)) (B h)).map
          countStateCenteredEmbedding_measurable.aemeasurable)
      (fun h z => quadraticLoss W (J h) z) {h : E p | ‖h‖ ≤ R} ≤
    liminf (fun n => fixedPartitionProjectedWindowRisk
      (categoricalMechanism (fixedPartitionCenteredMechanism (M n) (ψ θ₀) (σ n)) Q)
      (fun h => categoricalLaw (q (θ₀ + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h)))
      W J R r) atTop := by
  let C := fun n => categoricalMechanism
    (fixedPartitionCenteredMechanism (M n) (ψ θ₀) (σ n)) Q
  let N := fun n => (C n).postprocess (weightedRadialClip W 0 r)
    (weightedRadialClip_measurable W 0 r)
  have hN : ∀ n, IsApproxDP (N n) (ε n) (δ n) := by
    intro n
    apply IsApproxDP.postprocess
    exact isApproxDP_categoricalMechanism _ Q
      ((hM n).postprocess (M n) _ (centeredScaledReadout_measurable _ _)) (hε n) (hδ n)
  let risk := fun n => fixedPartitionProjectedWindowRisk (C n)
    (fun h => categoricalLaw (q (θ₀ + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h)))
    W J R r
  have hlow : dpExpandingWindowValue κ
      (fun h => (countStateLimitLaw (categoricalCountCovarianceFactor (q θ₀))
        lam (Real.sqrt (1 + lam)) (B h)).map
          countStateCenteredEmbedding_measurable.aemeasurable)
      (fun h z => quadraticLoss W (J h) z) {h : E p | ‖h‖ ≤ R} ≤
      liminf risk atTop := by
    have hh := countChannelModel_fixedTarget_value_le_sequence_liminf
      q θ₀ B hq J W hW ε δ hε hδ hτ hlam hk N hN {h : E p | ‖h‖ ≤ R}
    simpa only [risk, fixedPartitionProjectedWindowRisk, fixedPartitionWindowRisk,
      iSup_subtype, N, quadraticRisk_postprocess, Set.mem_setOf_eq] using hh
  exact hlow

/-- The bounded fixed-target risk also yields the real-valued lower bound. -/
theorem fixedPartition_fixedTarget_lower_of_model
    {X : Type*} [MeasurableSpace X] {p k d : ℕ}
    (q : E p → CategoricalParameter k) (θ₀ : E p) (B : E p →L[ℝ] E k)
    (hq : HasFDerivAt (fun θ => (q θ).val) B θ₀)
    (M : ∀ n, Mechanism X (E d) n)
    (Q : Option (Fin k) → Measure X) [∀ c, IsProbabilityMeasure (Q c)]
    (ψ : E p → E d) (σ : ℕ → ℝ) (J : E p → E d)
    (W : E d →L[ℝ] E d) (hW : PositiveDefinite W) (R r : ℝ) (hr : 0 ≤ r)
    (hwin : ∀ h : E p, ‖h‖ ≤ R → weightedNorm W (J h) ≤ r)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {lam κ : ℝ} (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam))
    (hk : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ)) :
    (dpExpandingWindowValue κ
      (fun h => (countStateLimitLaw (categoricalCountCovarianceFactor (q θ₀))
        lam (Real.sqrt (1 + lam)) (B h)).map
          countStateCenteredEmbedding_measurable.aemeasurable)
      (fun h z => quadraticLoss W (J h) z) {h : E p | ‖h‖ ≤ R}).toReal ≤
    liminf (fixedPartitionFixedTargetCategoricalRisk M Q
      (fun n h => categoricalLaw (q (θ₀ + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h)))
      W J ψ θ₀ σ R r) atTop := by
  let C := fun n => categoricalMechanism
    (fixedPartitionCenteredMechanism (M n) (ψ θ₀) (σ n)) Q
  let risk := fun n => fixedPartitionProjectedWindowRisk (C n)
    (fun h => categoricalLaw (q (θ₀ + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h)))
    W J R r
  have hlow := fixedPartition_fixedTarget_extended_lower_of_model
    q θ₀ B hq M Q ψ σ J W hW R r ε δ hε hδ hM hτ hlam hk
  have hW' : PositiveSemidefinite W := ⟨hW.1, fun h => by
    by_cases hh : h = 0
    · simp [hh]
    · exact (hW.2 h hh).le⟩
  have hbound : ∀ n, risk n ≤ (Real.toNNReal (4 * r ^ 2) : ℝ≥0∞) := by
    intro n
    exact fixedPartition_projectedWindowRisk_le_bound _ _ W J R r hW' hr
      (fun _ => inferInstance) hwin
  have hlimB : liminf risk atTop ≤ (Real.toNNReal (4 * r ^ 2) : ℝ≥0∞) := by
    have hh := liminf_le_liminf (f := atTop) (Eventually.of_forall hbound)
      (by isBoundedDefault) (by isBoundedDefault)
    simpa only [liminf_const] using hh
  exact (ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.coe_ne_top hlimB) hlow).trans
    (fixedPartition_toReal_liminf_le_liminf_toReal (Eventually.of_forall hbound))

end FormalDP

namespace FormalDP

/-- Actual categorical reconstruction risk has the finite-window profile lower
bound at the nonlinear moving target. Both `hWindowLowerJ` and the uniform
target error are derived internally from the model and its center derivative. -/
theorem fixedPartition_categorical_lower_of_model
    {X : Type*} [MeasurableSpace X] {p k d : ℕ}
    (q : E p → CategoricalParameter k) (θ₀ : E p) (B : E p →L[ℝ] E k)
    (hq : HasFDerivAt (fun θ => (q θ).val) B θ₀)
    (M : ∀ n, Mechanism X (E d) n)
    (Q : Option (Fin k) → Measure X) [∀ c, IsProbabilityMeasure (Q c)]
    (ψ : E p → E d) (J : E p →L[ℝ] E d) (hψ : HasFDerivAt ψ J θ₀)
    (W : E d →L[ℝ] E d) (hW : PositiveDefinite W) (R r : ℝ) (hR : 0 ≤ R) (hr : 0 ≤ r)
    (hmargin : ∃ η : ℝ, 0 < η ∧ ∀ h : E p, ‖h‖ ≤ R → weightedNorm W (J h) + η ≤ r)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {lam κ : ℝ} (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam))
    (hk : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ)) :
    (dpExpandingWindowValue κ
      (fun h => (countStateLimitLaw (categoricalCountCovarianceFactor (q θ₀))
        lam (Real.sqrt (1 + lam)) (B h)).map
          countStateCenteredEmbedding_measurable.aemeasurable)
      (fun h z => quadraticLoss W (J h) z) {h : E p | ‖h‖ ≤ R}).toReal ≤
    liminf (fixedPartitionCategoricalRisk M Q
      (fun n h => categoricalLaw (q (θ₀ + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h)))
      W ψ θ₀ (fun n => Real.sqrt (dpSigmaSq n (ε n) (δ n))) R r) atTop := by
  let σ := fun n => Real.sqrt (dpSigmaSq n (ε n) (δ n))
  have hσ : Tendsto σ atTop (𝓝 0) := by
    simpa only [σ, Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp
        (dpSigmaSq_tendsto_zero_of_tau_atTop ε δ hτ)
  have hσpos : ∀ᶠ n in atTop, 0 < σ n := by
    filter_upwards [eventually_gt_atTop (0 : ℕ),
      dpGamma_eventually_ne_zero_of_dpTau_tendsto_atTop ε δ hε hδ hτ] with n hn hγn
    exact Real.sqrt_pos.mpr (dpSigmaSq_pos_of_pos hn (hε n) (hδ n) hγn)
  obtain ⟨e, he0, he, herr⟩ := HasFDerivAt.exists_fixedRadius_normalized_error
    hψ σ (fun _ => Real.sqrt_nonneg _) hσpos hσ hR
  have hclose : ∀ᶠ n in atTop, ∀ h : E p, ‖h‖ ≤ R →
      weightedNorm W (J h - fixedPartitionWindowTarget ψ θ₀ (σ n) h) ≤
        Real.sqrt ‖W‖ * e n := by
    filter_upwards [herr] with n hn h hh
    apply (weightedNorm_le_opNorm W _).trans
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    simpa only [fixedPartitionWindowTarget, centeredScaledReadout, norm_sub_rev] using hn h hh
  have hW' : PositiveSemidefinite W := ⟨hW.1, fun h => by
    by_cases hh : h = 0
    · simp [hh]
    · exact (hW.2 h hh).le⟩
  apply fixedPartition_liminf_categoricalRisk_ge_of_fixedTarget M Q _ ψ θ₀ W J σ
    hW' hR hr (fun _ _ => inferInstance) hmargin
    (fun n => mul_nonneg (Real.sqrt_nonneg _) (he0 n))
    (by simpa using he.const_mul (Real.sqrt ‖W‖)) hclose
  apply fixedPartition_fixedTarget_lower_of_model q θ₀ B hq M Q ψ σ J W hW R r hr
    _ ε δ hε hδ hM hτ hlam hk
  obtain ⟨η, hη, hmargin⟩ := hmargin
  intro h hh
  exact (le_add_of_nonneg_right hη.le).trans (hmargin h hh)

end FormalDP

namespace FormalDP

/-- Bounded projected loss transfers from the frozen experiment to the actual
experiment using TV only inside the window. The actual risk may be infinite. -/
theorem fixedPartition_projectedWindowRisk_le_quadratic_add
    {X : Type*} [MeasurableSpace X] {p d n : ℕ}
    (K : Mechanism X (E d) n) (P Pbar : E p → Measure X) (W : E d →L[ℝ] E d)
    (w : E p → E d) {R r : ℝ}
    (hW : PositiveSemidefinite W) (hr : 0 ≤ r)
    (hP : ∀ h, IsProbabilityMeasure (P h))
    (hPbar : ∀ h, IsProbabilityMeasure (Pbar h))
    (hwin : ∀ h, ‖h‖ ≤ R → weightedNorm W (w h) ≤ r)
    {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hTV : ∀ h, ‖h‖ ≤ R → probabilityTV (iidLaw (P h) n) (iidLaw (Pbar h) n) ≤ c) :
    fixedPartitionProjectedWindowRisk K Pbar W w R r ≤
      fixedPartitionQuadraticWindowRisk K P W w R + ENNReal.ofReal (4 * r ^ 2) * c := by
  have hb := fixedPartition_windowRisk_le_add K P Pbar
    (fun h z => quadraticLoss W (w h) (weightedRadialClip W 0 r z))
    (fun h => (measurable_quadraticLoss W (w h)).comp (weightedRadialClip_measurable W 0 r))
    (Real.toNNReal (4 * r ^ 2)) c hc
    (fun h hh z => quadraticLoss_weightedRadialClip_bound W hW 0 r hr (w h)
      (by simpa only [sub_zero] using hwin h hh) z) hP hPbar hTV
  exact hb.trans (add_le_add
    (fixedPartition_projectedWindowRisk_le K P W w R r hW hr hwin) le_rfl)

/-- Extended-risk transfer with a window TV limsup. Projection need only be
valid eventually; no finiteness or boundedness of the unprojected risk is used.
The exact residual constant is retained by sending the TV slack to zero. -/
theorem fixedPartition_liminf_windowRisk_le_add_tv
    {C X : Type*} [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C]
    [MeasurableSpace X] {p d : ℕ}
    (K : ∀ n, Mechanism X (E d) n) (P : ℕ → E p → Measure X)
    (Q : C → Measure X) [∀ c, IsProbabilityMeasure (Q c)]
    (q : ℕ → E p → Measure C) [∀ n h, IsProbabilityMeasure (q n h)]
    (W : E d →L[ℝ] E d) (w : ℕ → E p → E d) {R r : ℝ}
    (hW : PositiveSemidefinite W) (hr : 0 ≤ r)
    (hP : ∀ n h, IsProbabilityMeasure (P n h))
    (hwin : ∀ᶠ n in atTop, ∀ h, ‖h‖ ≤ R → weightedNorm W (w n h) ≤ r)
    {c : ℝ≥0∞}
    (hlower : c ≤ liminf (fun n => fixedPartitionProjectedWindowRisk
      (categoricalMechanism (K n) Q) (q n) W (w n) R r) atTop)
    {cTV : ℝ} (hcTV : 0 ≤ cTV)
    (hTV : limsup (fun n => ⨆ h : {h : E p // ‖h‖ ≤ R},
      probabilityTV (iidLaw (P n h.val) n) (iidLaw (cellKernel Q ∘ₘ q n h.val) n)) atTop
        ≤ ENNReal.ofReal cTV) :
    c ≤ liminf (fun n => fixedPartitionQuadraticWindowRisk (K n) (P n) W (w n) R) atTop
      + ENNReal.ofReal (4 * r ^ 2) * ENNReal.ofReal cTV := by
  let a := fun n => fixedPartitionQuadraticWindowRisk (K n) (P n) W (w n) R
  have hslack (e : ℝ) (he : 0 < e) :
      c ≤ liminf a atTop + ENNReal.ofReal (4 * r ^ 2) * ENNReal.ofReal (cTV + e) := by
    have heTV := eventually_lt_of_limsup_lt
      (hTV.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < cTV + e)).mpr
        (by linarith : cTV < cTV + e)))
    have hper : ∀ᶠ n in atTop,
        fixedPartitionProjectedWindowRisk (categoricalMechanism (K n) Q) (q n) W (w n) R r ≤
          a n + ENNReal.ofReal (4 * r ^ 2) * ENNReal.ofReal (cTV + e) := by
      filter_upwards [hwin, heTV] with n hn ht
      change fixedPartitionWindowRisk (categoricalMechanism (K n) Q) (q n)
        (fun h z => quadraticLoss W (w n h) (weightedRadialClip W 0 r z)) R ≤ _
      rw [fixedPartition_windowRisk_categorical_eq_frozen (K n) Q (q n)
        (fun h z => quadraticLoss W (w n h) (weightedRadialClip W 0 r z))
        (fun h => (measurable_quadraticLoss W (w n h)).comp
          (weightedRadialClip_measurable W 0 r)) R]
      apply fixedPartition_projectedWindowRisk_le_quadratic_add (K n) (P n) _ W (w n)
        hW hr (hP n) (fun _ => inferInstance) hn ENNReal.ofReal_ne_top
      intro h hh
      exact (le_iSup (fun h : {h : E p // ‖h‖ ≤ R} =>
        probabilityTV (iidLaw (P n h.val) n) (iidLaw (cellKernel Q ∘ₘ q n h.val) n))
        ⟨h, hh⟩).trans ht.le
    have hlim := liminf_le_liminf (f := atTop) hper
      (by isBoundedDefault) (by isBoundedDefault)
    rw [liminf_add_const atTop a _ (by isBoundedDefault) (by isBoundedDefault)] at hlim
    exact hlower.trans hlim
  have hlim : Tendsto (fun j : ℕ => liminf a atTop + ENNReal.ofReal (4 * r ^ 2) *
      ENNReal.ofReal (cTV + 1 / ((j : ℝ) + 1))) atTop
      (𝓝 (liminf a atTop + ENNReal.ofReal (4 * r ^ 2) * ENNReal.ofReal cTV)) := by
    have ht : Tendsto (fun j : ℕ => cTV + 1 / ((j : ℝ) + 1)) atTop (𝓝 cTV) := by
      simpa using (tendsto_const_nhds (x := cTV)).add tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_const_nhds.add
      ((ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).continuousAt.tendsto.comp
        (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht))
  exact ge_of_tendsto hlim (Eventually.of_forall fun (j : ℕ) => hslack (1 / ((j : ℝ) + 1)) (by positivity))

/-- A strict target margin and center differentiability imply eventual
projection validity on the whole fixed ball, including finite zero-scale prefixes. -/
theorem fixedPartition_windowTarget_eventually_mem_ball_of_deriv
    {p d : ℕ} {ψ : E p → E d} {θ₀ : E p} {J : E p →L[ℝ] E d}
    (hψ : HasFDerivAt ψ J θ₀) (σ : ℕ → ℝ) (hσ : ∀ n, 0 ≤ σ n)
    (hσpos : ∀ᶠ n in atTop, 0 < σ n) (hσlim : Tendsto σ atTop (𝓝 0))
    (W : E d →L[ℝ] E d) (hW : PositiveSemidefinite W) {R r : ℝ} (hR : 0 ≤ R)
    (hmargin : ∃ η : ℝ, 0 < η ∧ ∀ h, ‖h‖ ≤ R → weightedNorm W (J h) + η ≤ r) :
    ∀ᶠ n in atTop, ∀ h, ‖h‖ ≤ R →
      weightedNorm W (fixedPartitionWindowTarget ψ θ₀ (σ n) h) ≤ r := by
  obtain ⟨e, he0, he, herr⟩ := HasFDerivAt.exists_fixedRadius_normalized_error
    hψ σ hσ hσpos hσlim hR
  obtain ⟨η, hη, hmargin⟩ := hmargin
  have hδ : Tendsto (fun n => Real.sqrt ‖W‖ * e n) atTop (𝓝 0) := by
    simpa using he.const_mul (Real.sqrt ‖W‖)
  have hsmall := ((tendsto_order.1 hδ).2 η hη).mono fun n hn => hn.le
  filter_upwards [herr, hsmall] with n hn hsmall
  apply fixedPartition_windowTarget_mem_ball W hW (J := (J : E p → E d))
    (δ := Real.sqrt ‖W‖ * e n)
  · intro h hh
    apply (weightedNorm_le_opNorm W _).trans
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    simpa only [fixedPartitionWindowTarget, centeredScaledReadout, norm_sub_rev] using hn h hh
  · intro h hh
    linarith [hmargin h hh]

end FormalDP

namespace FormalDP

/-- The moving-target lower bound in extended risk, with finiteness derived
only for the bounded projected experiment. -/
theorem fixedPartition_categorical_extended_lower_of_model
    {X : Type*} [MeasurableSpace X] {p k d : ℕ}
    (q : E p → CategoricalParameter k) (θ₀ : E p) (B : E p →L[ℝ] E k)
    (hq : HasFDerivAt (fun θ => (q θ).val) B θ₀)
    (M : ∀ n, Mechanism X (E d) n)
    (Q : Option (Fin k) → Measure X) [∀ c, IsProbabilityMeasure (Q c)]
    (ψ : E p → E d) (J : E p →L[ℝ] E d) (hψ : HasFDerivAt ψ J θ₀)
    (W : E d →L[ℝ] E d) (hW : PositiveDefinite W) (R r : ℝ) (hR : 0 ≤ R) (hr : 0 ≤ r)
    (hmargin : ∃ η : ℝ, 0 < η ∧ ∀ h : E p, ‖h‖ ≤ R → weightedNorm W (J h) + η ≤ r)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {lam κ : ℝ} (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam))
    (hk : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ)) :
    dpExpandingWindowValue κ
      (fun h => (countStateLimitLaw (categoricalCountCovarianceFactor (q θ₀))
        lam (Real.sqrt (1 + lam)) (B h)).map
          countStateCenteredEmbedding_measurable.aemeasurable)
      (fun h z => quadraticLoss W (J h) z) {h : E p | ‖h‖ ≤ R} ≤
    liminf (fun n => fixedPartitionProjectedWindowRisk
      (categoricalMechanism (fixedPartitionCenteredMechanism (M n) (ψ θ₀)
        (Real.sqrt (dpSigmaSq n (ε n) (δ n)))) Q)
      (fun h => categoricalLaw (q (θ₀ + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h)))
      W (fixedPartitionWindowTarget ψ θ₀ (Real.sqrt (dpSigmaSq n (ε n) (δ n)))) R r) atTop := by
  let σ := fun n => Real.sqrt (dpSigmaSq n (ε n) (δ n))
  let C := fun n => categoricalMechanism
    (fixedPartitionCenteredMechanism (M n) (ψ θ₀) (σ n)) Q
  let qn := fun n h => categoricalLaw (q (θ₀ + σ n • h))
  let fixed := fun n => fixedPartitionProjectedWindowRisk (C n) (qn n) W J R r
  let moving := fun n => fixedPartitionProjectedWindowRisk (C n) (qn n) W
    (fixedPartitionWindowTarget ψ θ₀ (σ n)) R r
  have hW' : PositiveSemidefinite W := ⟨hW.1, fun h => by
    by_cases hh : h = 0
    · simp [hh]
    · exact (hW.2 h hh).le⟩
  have hJ : ∀ h, ‖h‖ ≤ R → weightedNorm W (J h) ≤ r := by
    obtain ⟨η, hη, hJ⟩ := hmargin
    intro h hh
    linarith [hJ h hh]
  have hfixed : ∀ n, fixed n ≤ ENNReal.ofReal (4 * r ^ 2) := fun n =>
    fixedPartition_projectedWindowRisk_le_bound _ _ W J R r hW' hr
      (fun _ => inferInstance) hJ
  have hfixlim : liminf fixed atTop ≤ ENNReal.ofReal (4 * r ^ 2) := by
    simpa only [liminf_const] using liminf_le_liminf (f := atTop)
      (Eventually.of_forall hfixed) (by isBoundedDefault) (by isBoundedDefault)
  have hfix := fixedPartition_fixedTarget_extended_lower_of_model
    q θ₀ B hq M Q ψ σ J W hW R r ε δ hε hδ hM hτ hlam hk
  have hvalfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hfix.trans hfixlim)
  have hσ : Tendsto σ atTop (𝓝 0) := by
    simpa only [σ, Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp
        (dpSigmaSq_tendsto_zero_of_tau_atTop ε δ hτ)
  have hσpos : ∀ᶠ n in atTop, 0 < σ n := by
    filter_upwards [eventually_gt_atTop (0 : ℕ),
      dpGamma_eventually_ne_zero_of_dpTau_tendsto_atTop ε δ hε hδ hτ] with n hn hγn
    exact Real.sqrt_pos.mpr (dpSigmaSq_pos_of_pos hn (hε n) (hδ n) hγn)
  have hball := fixedPartition_windowTarget_eventually_mem_ball_of_deriv
    hψ σ (fun _ => Real.sqrt_nonneg _) hσpos hσ W hW' hR hmargin
  have hbound : ∀ᶠ n in atTop, moving n ≤ ENNReal.ofReal (4 * r ^ 2) := by
    filter_upwards [hball] with n hn
    exact fixedPartition_projectedWindowRisk_le_bound _ _ W _ R r hW' hr
      (fun _ => inferInstance) hn
  have hmovlim : liminf moving atTop ≤ ENNReal.ofReal (4 * r ^ 2) := by
    simpa only [liminf_const] using liminf_le_liminf (f := atTop)
      hbound (by isBoundedDefault) (by isBoundedDefault)
  have hreal := fixedPartition_categorical_lower_of_model
    q θ₀ B hq M Q ψ J hψ W hW R r hR hr hmargin ε δ hε hδ hM hτ hlam hk
  change _ ≤ liminf (fun n => (moving n).toReal) atTop at hreal
  rw [ENNReal.liminf_toReal_eq ENNReal.ofReal_ne_top hbound] at hreal
  exact (ENNReal.toReal_le_toReal hvalfin
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hmovlim)).mp hreal

end FormalDP

namespace FormalDP

/-- Centering and scaling preserve the exact extended window risk, including
infinite risks and a zero scale. -/
theorem fixedPartition_normalizedWindowRisk_eq
    {X : Type*} [MeasurableSpace X] {p d n : ℕ}
    (M : Mechanism X (E d) n) (P : E p → Measure X)
    (W : E d →L[ℝ] E d) (ψ : E p → E d) (θ₀ : E p) (σ R : ℝ) :
    fixedPartitionQuadraticWindowRisk (fixedPartitionCenteredMechanism M (ψ θ₀) σ)
      P W (fixedPartitionWindowTarget ψ θ₀ σ) R =
    ENNReal.ofReal (σ⁻¹ ^ 2) * ⨆ h : {h : E p // ‖h‖ ≤ R},
      quadraticRisk M (iidLaw (P h.val) n) W (ψ (θ₀ + σ • h.val)) := by
  unfold fixedPartitionQuadraticWindowRisk fixedPartitionWindowRisk
  rw [ENNReal.mul_iSup]
  apply iSup_congr
  intro h
  rw [mechanismRisk_iidOutputLaw _ _ _ (measurable_quadraticLoss _ _)]
  exact centeredScaledReadout_iidQuadraticRisk M (P h.val) (ψ θ₀)
    (ψ (θ₀ + σ • h.val)) σ⁻¹ W

end FormalDP

namespace FormalDP

/-- Actual normalized risk dominates the finite-window profile value up to
the frozen-product TV residual. Original risks need not be finite, and TV
is only required as a limsup over the fixed local window. -/
theorem fixedPartition_modelRisk_lower_of_tv
    {X : Type*} [MeasurableSpace X] {p k d : ℕ}
    (q : E p → CategoricalParameter k) (θ₀ : E p) (B : E p →L[ℝ] E k)
    (hq : HasFDerivAt (fun θ => (q θ).val) B θ₀)
    (M : ∀ n, Mechanism X (E d) n)
    (Q : Option (Fin k) → Measure X) [∀ c, IsProbabilityMeasure (Q c)]
    (ψ : E p → E d) (J : E p →L[ℝ] E d) (hψ : HasFDerivAt ψ J θ₀)
    (W : E d →L[ℝ] E d) (hW : PositiveDefinite W) (R r : ℝ) (hR : 0 ≤ R) (hr : 0 ≤ r)
    (hmargin : ∃ η : ℝ, 0 < η ∧ ∀ h : E p, ‖h‖ ≤ R → weightedNorm W (J h) + η ≤ r)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {lam κ : ℝ} (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam))
    (hk : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (P : ℕ → E p → Measure X) (hP : ∀ n h, IsProbabilityMeasure (P n h))
    {cTV : ℝ} (hcTV : 0 ≤ cTV)
    (hTV : limsup (fun n => ⨆ h : {h : E p // ‖h‖ ≤ R},
      probabilityTV (iidLaw (P n h.val) n)
        (iidLaw (cellKernel Q ∘ₘ categoricalLaw
          (q (θ₀ + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h.val))) n)) atTop
      ≤ ENNReal.ofReal cTV) :
    dpExpandingWindowValue κ
      (fun h => (countStateLimitLaw (categoricalCountCovarianceFactor (q θ₀))
        lam (Real.sqrt (1 + lam)) (B h)).map
          countStateCenteredEmbedding_measurable.aemeasurable)
      (fun h z => quadraticLoss W (J h) z) {h : E p | ‖h‖ ≤ R} ≤
    liminf (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
      ⨆ h : {h : E p // ‖h‖ ≤ R}, quadraticRisk (M n) (iidLaw (P n h.val) n)
        W (ψ (θ₀ + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h.val))) atTop
      + ENNReal.ofReal (4 * r ^ 2) * ENNReal.ofReal cTV := by
  let σ := fun n => Real.sqrt (dpSigmaSq n (ε n) (δ n))
  have hW' : PositiveSemidefinite W := ⟨hW.1, fun h => by
    by_cases hh : h = 0
    · simp [hh]
    · exact (hW.2 h hh).le⟩
  have hσ : Tendsto σ atTop (𝓝 0) := by
    simpa only [σ, Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp
        (dpSigmaSq_tendsto_zero_of_tau_atTop ε δ hτ)
  have hσpos : ∀ᶠ n in atTop, 0 < σ n := by
    filter_upwards [eventually_gt_atTop (0 : ℕ),
      dpGamma_eventually_ne_zero_of_dpTau_tendsto_atTop ε δ hε hδ hτ] with n hn hγn
    exact Real.sqrt_pos.mpr (dpSigmaSq_pos_of_pos hn (hε n) (hδ n) hγn)
  have hball := fixedPartition_windowTarget_eventually_mem_ball_of_deriv
    hψ σ (fun _ => Real.sqrt_nonneg _) hσpos hσ W hW' hR hmargin
  have hlow := fixedPartition_categorical_extended_lower_of_model
    q θ₀ B hq M Q ψ J hψ W hW R r hR hr hmargin ε δ hε hδ hM hτ hlam hk
  have hmain := fixedPartition_liminf_windowRisk_le_add_tv
    (fun n => fixedPartitionCenteredMechanism (M n) (ψ θ₀) (σ n)) P Q
    (fun n h => categoricalLaw (q (θ₀ + σ n • h))) W
    (fun n => fixedPartitionWindowTarget ψ θ₀ (σ n)) hW' hr hP hball hlow hcTV hTV
  have hscale (n : ℕ) : (σ n)⁻¹ ^ 2 = (dpSigmaSq n (ε n) (δ n))⁻¹ := by
    simp only [σ, inv_pow]
    rw [Real.sq_sqrt]
    unfold dpSigmaSq
    positivity
  simpa only [fixedPartition_normalizedWindowRisk_eq, hscale] using hmain

end FormalDP
